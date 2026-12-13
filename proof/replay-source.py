#!/usr/bin/env python3
"""Compile the bounded census in a new directory and reproduce the 116 axiom audits."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / 'kernel'
RECEIPT = HERE / 'historical-kernel.json'
ENTRY = 'TwinHistoricalCensus'
ALLOWED = {'Classical.choice', 'Quot.sound', 'propext'}
MODULE = re.compile(r'[A-Za-z][A-Za-z0-9_]*\Z')
IMPORT = re.compile(r'^(?:(?:public|private)\s+)?(?:meta\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*(?:[ \t]+[A-Za-z][A-Za-z0-9_.]*)*)$', re.M)

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def run(args, *, cwd, env, stdin=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, input=stdin, capture_output=True)
    if p.returncode:
        raise RuntimeError(f'{args[0]} failed ({p.returncode}):\n{p.stdout}{p.stderr}')
    return p.stdout

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('build', type=Path, help='New empty output directory (must not already exist)')
    cli.add_argument('--lean', default='lean', help='Path to Lean 4.24.0')
    cli.add_argument('--upstream', type=Path, action='append', default=[],
                     help='Pinned upstream Lean object directory, repeat as needed (not project objects)')
    options = cli.parse_args()
    build = options.build.resolve()
    if build == HERE or HERE in build.parents:
        cli.error('use a build directory outside proof/')
    if build.exists():
        cli.error('existing output refused: a cold replay starts from an empty directory')
    recipe = json.loads(RECEIPT.read_text())
    source_index = json.loads((SOURCE / 'sources.json').read_text())
    if {p.name for p in SOURCE.iterdir()} != {'sources.json', *(f'{n}.lean' for n in source_index)}:
        raise RuntimeError('unexpected or missing source file in release')
    upstream = [p.resolve(strict=True) for p in options.upstream]
    env = dict(os.environ)
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN'):
        env.pop(k,None)
    env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *upstream]))
    version = run([options.lean, '--version'], cwd=HERE, env=env).strip()
    if version != recipe['lean']:
        raise RuntimeError('wrong Lean toolchain: '+version)
    for name, expected in source_index.items():
        if not MODULE.fullmatch(name) or digest(SOURCE / (name+'.lean')) != expected:
            raise RuntimeError('source digest mismatch: '+name)
        if any((p / (name+'.olean')).exists() for p in upstream):
            raise RuntimeError('project proof object present in upstream-only library: '+name)
    for n,(s,_) in recipe['modules'].items():
        if source_index.get(n) != s:
            raise RuntimeError('historical source mismatch: '+n)
    build.mkdir(parents=True)
    compiled = {}
    active = set()
    core = Path(run([options.lean, '--print-libdir'], cwd=HERE, env=env).strip())
    def visit(name):
        if name in compiled:
            return
        if name in active:
            raise RuntimeError('cyclic import: '+name)
        if name not in source_index:
            if any((p / Path(*name.split('.')).with_suffix('.olean')).is_file() for p in [*upstream,core]):
                return
            # Not on the transitive closure of the declared source and upstream modules.
            raise RuntimeError('unpackaged import: '+name)
        active.add(name)
        path = SOURCE / (name+'.lean')
        text = '\n'.join(line.split('--',1)[0] for line in path.read_text().splitlines())
        for line in IMPORT.findall(text):
            for imp in line.split():
                visit(imp)
        obj = build/(name+'.olean')
        with tempfile.TemporaryDirectory(dir=build) as d:
            folder = Path(d)
            shutil.copyfile(path, folder/path.name)
            run([options.lean,'-j','1','-s','65536','-o',obj.name,path.name],cwd=folder,env=env)
            hash_value = digest(folder/obj.name)
            expected_pair = recipe['modules'].get(name)
            expected = expected_pair[1] if expected_pair else recipe['external'].get(name)
            if expected and hash_value != expected:
                raise RuntimeError('historical object hash mismatch: '+name)
            (folder/obj.name).replace(obj)
            for suffix in ('.olean.private','.olean.server'):
                extra=folder/(name+suffix)
                if extra.exists():
                    extra.replace(build/extra.name)
        compiled[name] = hash_value
        active.remove(name)
        print(f'[{len(compiled)}/{len(source_index)}] {name}',flush=True)

    visit(ENTRY)
    if set(compiled) != set(source_index):
        raise RuntimeError('packaged source includes files outside the Lean import closure')
    names = recipe['conclusions']
    probe = '\n'.join(['import '+ENTRY,*('#print axioms '+n for n in names)])
    report = run([options.lean,'-DwarningAsError=true','--stdin'],cwd=build,env=env,stdin=probe)
    results = {}
    for name, expected in names.items():
        found = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]",report)
        if found:
            actual = sorted(s.strip() for s in found[1].split(',') if s.strip())
        elif f"'{name}' does not depend on any axioms" in report:
            actual = []
        else:
            raise RuntimeError('missing named axiom check: '+name)
        if set(actual)-ALLOWED or actual != sorted(expected):
            raise RuntimeError(f'unexpected axiom result for {name}: {actual!r}')
        results[name]=actual
    (build/'replay-receipt.json').write_text(json.dumps(dict(lean=version,top=ENTRY,modules=compiled,conclusions=results),indent=2)+'\n')
    print(f'{len(compiled)} project modules built from source, {len(names)} named axiom reports matched.')

if __name__=='__main__':
    main()

