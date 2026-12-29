"""Run G2.2 audits with Python >= 3.10 and assertions enabled.
--quick uses only the standard library. The default adds NumPy, SciPy,
SymPy and g++ for the earlier suite. Rebuild Lean separately.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import os
import tempfile
import time

base = Path(__file__).resolve().parent
checks = base/'checks'


def verify(root, name, expected):
    target = (root/name).resolve()
    if not target.is_relative_to(root) or sha256(target.read_bytes()).hexdigest()!=expected:
        raise ValueError(f"Digest or path mismatch for {name}")


def new_checks(quick):
    if not __debug__:
        raise ValueError('Run without -O or PYTHONOPTIMIZE')
    for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
        os.environ[key]='1'
    for line in (base/'SHA256SUMS').read_text().splitlines():
        digest,name = line.split('  ',1)
        verify(base,name,digest)
    for line in (base/'CORE.sha256').read_text().splitlines():
        digest,name = line.split('  ',1)
        verify(base,name,digest)
    print("Packet and core digests match", flush=True)
    names = ['ordinary','ordered','endpoint','thinning','transfer_test','certificate']
    if not quick:
        names += ['half_size','iteration']
    for name in names:
        start = time.monotonic()
        observed = subprocess.check_output([sys.executable,'-B',str(checks/(name+'.py'))])
        expected = (checks/(name+'.txt')).read_bytes()
        same = observed.splitlines()==expected.splitlines()
        if not same and name=='iteration':
            lines, target = observed.splitlines(), expected.splitlines()
            same = (len(lines)==len(target) and lines[0]==target[0] and
                    all(len(x.split())==len(y.split()) and x.split()[:2]==y.split()[:2] and
                        all(abs(float(a)-float(b))<1e-8 for a,b in zip(x.split()[2:],y.split()[2:]))
                        for x,y in zip(lines[1:],target[1:])))
        if not same:
            raise ValueError(name+" output differs. Inspect the result on this system.")
        label = "byte-identical" if expected==observed else "matched within documented tolerance"
        print(f"PASS {name} ({label}, {time.monotonic()-start:.2f} s)", flush=True)


def newton(old):
    # The comparator and the trial use different solvers, the same formula
    # and shared numerical dependencies. No claim of independent verification.
    import importlib.util
    old = old.resolve()
    verify(old, "checks/local.py", "b6b27fb8a44ae54d9cac82c5e9b4086476736a65198132b79c20e38c2b7ba690")
    sys.path.insert(0,str(checks))
    from iteration import SAMPLE,measures
    spec = importlib.util.spec_from_file_location('newton_reference',old/'checks'/'local.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    delta = []
    for n in SAMPLE:
        z,b,s2,p,res = module.balance(module.board('queens',n))
        diff = abs(b-1.5*s2-measures(n)[-1])
        if not diff < 1e-10:
            raise ValueError(f"Newton comparison failed at {n}")
        delta.append(diff)
    print(f"PASS {len(delta)} Newton comparisons, maximum absolute log difference {max(delta):.4g}")



def compare_record(script, record):
    out = subprocess.check_output([sys.executable,'-B', str(base/script)])
    if out.splitlines() != (base/record).read_bytes().splitlines():
        raise ValueError("Check failed for "+script)
    print("PASS "+script,flush=True)


def previous_suite():
    with tempfile.TemporaryDirectory() as work:
        dest=Path(work)/'observed'
        subprocess.run([sys.executable,'-B',str(base/'baseline/checks/run.py'),
                        '--out', str(dest)], check=True)
        if len(list(dest.iterdir()))!=12:
            raise ValueError('Expected 12 baseline records')
        exact=sum(p.read_bytes()==(base/'baseline/checks'/p.name).read_bytes()
                  for p in dest.iterdir())
        print(f"PASS G2.0 including {exact}/12 byte-identical records",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick",action="store_true")
    args=parser.parse_args()
    new_checks(args.quick)
    compare_record('formal/check_board.py','logs/board.txt')
    if not args.quick:
        newton(base/'baseline')
        compare_record('baseline/evidence/conditioning.py','baseline/evidence/conditioning.txt')
        previous_suite()
    print('PASS. Formal checks use formal/verify.py separately.')
