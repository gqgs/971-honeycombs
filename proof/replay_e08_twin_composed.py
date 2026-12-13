"""Replay the binding to both historical component banks and the previous physical census."""
import argparse,shutil
from pathlib import Path
from replay_e08_twin_geometry import prepare,verified
from generate_e08_twin_quotient import compile_keys,finish
from generate_e08_twin_minimal import barrier
from generate_e08_twin_old_readers import readers
from generate_e08_twin_joint_labels import embeddings
from generate_e08_twin_exact_banks import bank_proofs
def generate(source,work,build):
    data=prepare(source,work,build)
    compile_keys(data,work,build);finish(data,work,build)
    barrier(data,work,build);readers(source,work,data,build)
    embeddings(data,work,build);bank_proofs(data,build)
    for n in ['NativeFacetFingerprint','TwinPositive','TwinNativeQuotients','NativeMinimumFlagStates','TwinCompleteBits',
              'TwinPreviousCensus','NativeIndependentSelections','TwinHistoricalCensus']:
        shutil.copyfile(source/(n+'.lean'),build/(n+'.lean'))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('build',type=Path);p.add_argument('--screen',type=Path,required=True)
    a=p.parse_args();source=Path(__file__).resolve().parent;build=a.build.resolve()
    generate(source,a.screen.resolve(),build)
    verified(source,build,source/'LONG-ERASURE-MENU/e08-twin-composed-kernel.json')
