"""Reconstruct the authenticated E08 native bank and run two exact flag comparisons."""
import argparse,json,subprocess
from hashlib import sha256
from pathlib import Path
from restore_canonical_e08 import digest,reconstruct,physical_prefix,e08_chunk
from screen_e08_geometry import screen,read_codes

def check_bank(source,work,stream):
    archive=work/'original-longer.bank'
    expected=(source/'mixed-hashes.txt').read_text().splitlines()[1].split()[2]
    if not archive.exists():
        with stream.open('rb') as f,(work/'long-bank-counts.log').open('wb') as log:
            subprocess.run([work/'mixed_native',archive],stdin=f,stdout=log,check=True)
    assert digest(archive)==expected
    with archive.open('rb') as b:
        assert b''.join(next(b) for _ in range(118))==(source/'LONG-ERASURE-MENU/components.bank').read_bytes()
        assert b''.join(next(b) for _ in range(190))==(work/'e08.bank').read_bytes()
    assert (work/'e08-independent.bank').read_bytes()==(work/'e08.bank').read_bytes()

def receipt(source,work):
    import collections
    z=json.loads((work/'e08-screen.json').read_text());fast=[list(map(int,s.split())) for s in (work/'fast.log').read_text().splitlines()]
    physical=[list(map(int,s.split())) for s in (work/'geometric.log').read_text().splitlines()]
    assert len(fast)==190 and all(x[:4]+x[-2:]==y[:6] for x,y in zip(fast,physical,strict=True))
    assert len(z['rows'])==190 and all(row['row']==i and len(row['words'])==fast[i][-1] for i,row in enumerate(z['rows']))
    for block in ('full','material'):
        ids,sizes,_=read_codes(work/(block+'.codes'))
        it=(list(map(int,s.split())) for s in (work/(block+'-independent.txt')).read_text().splitlines())
        assert all(row==[i,sizes[i]] for row,i in zip(it,ids,strict=True))
    incidence=collections.Counter(m for row in z['rows'] for ls in row['new_material'] for m in ls)
    return dict(historical_stream=digest(work/'longer-input.txt'),historical_bank=digest(work/'original-longer.bank'),
        e08_input=digest(work/'e08-input.txt'),e08_bank=digest(work/'e08.bank'),bank_lines_one_based=[119,308],rows=len(fast),
        settings=sum(v[-1] for v in fast),geometric_component_tests=sum(v[6] for v in physical),
        flag_languages=z['E08_languages'],old_languages=z['overlap'],new_flag_languages=z['total_languages']-z['first_new'],
        bipartite_minimal_graphs=z['bipartite_E08'],new_languages_using_only_old_material=z['new_languages_with_old_material'],
        earlier_material_languages=z['old_material'],new_component_languages=[dict(label=m,states=n,first=k,settings=incidence[m]) for m,n,k in z['new_material']],
        screen_sha256=digest(work/'e08-screen.json'),independent_flags=digest(work/'full-independent.txt'),
        independent_components=digest(work/'material-independent.txt'))
def run(source,work,worker,prepared=False):
    if not __debug__ or source==work:raise ValueError('Use enabled assertions and a separate work directory')
    work.mkdir(exist_ok=True,parents=True)
    if not prepared:
        stream=reconstruct(source,work,worker);physical_prefix(source,work,stream)
        subprocess.run(['c++','-std=c++17','-O3',str(source/'even_global_canon.cpp'),'-o',str(work/'even_global_canon')],check=True)
        result=screen(source,work);(work/'e08-screen.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
        subprocess.run(['c++','-std=c++17','-O3',str(source/'verify_e08_flag_partition.cpp'),'-o',str(work/'alt-canon')],check=True)
        for n,g in [('full','flag'),('material','material')]:
            with (work/(g+'-graphs.txt')).open('rb') as f,(work/(n+'-independent.txt')).open('wb') as o:
                subprocess.run([work/'alt-canon'],stdin=f,stdout=o,check=True)
    stream=work/'longer-input.txt'
    assert digest(stream)==(source/'mixed-hashes.txt').read_text().splitlines()[1].split()[1]
    e08_chunk(source,work,stream);check_bank(source,work,stream)
    record=receipt(source,work)
    assert record==json.loads((source/'LONG-ERASURE-MENU/e08-canonical-screen.json').read_text())
    print(record['rows'],'rows;',record['settings'],'settings;',record['new_flag_languages'],'additional finite languages')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('--worker',type=Path,required=True);p.add_argument('--prepared',action='store_true')
    args=p.parse_args();run(Path(__file__).resolve().parent,args.work.resolve(),args.worker.resolve(),args.prepared)
