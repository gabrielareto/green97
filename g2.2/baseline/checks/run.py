"""Recompute the finite checks in a fresh directory and compare their outputs."""
import argparse
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
QUICK = ("parity", "twins", "private_series", "limits")
FULL = QUICK + ("exact", "local", "mixed", "history", "entropy", "survivor", "wrap", "predict")


def compare(result):
    expected = (HERE / result.name).read_text(encoding="utf-8").splitlines()
    actual = result.read_text(encoding="utf-8").splitlines()
    if len(actual) != len(expected):
        raise SystemExit(f"{result.name} has {len(actual)} lines, expected {len(expected)}")
    rel = 2e-5 if result.stem in ("local", "mixed") else 1e-9
    for i, (a, b) in enumerate(zip(actual, expected), 1):
        if a == b:
            continue
        error = f"{result.name}, line {i}\n  expected {b}\n  obtained {a}"
        if len(a.split()) != len(b.split()):
            raise SystemExit(error)
        for x, y in zip(a.split(), b.split()):
            if x == y:
                continue
            # Integer counts, fractions, symbols and the 70-digit decimal run
            # must reproduce exactly. Only floating-point fields may vary.
            if result.stem != "limits" and ("." in y or "e" in y.lower()):
                try:
                    if math.isclose(float(x), float(y), rel_tol=rel, abs_tol=1e-10):
                        continue
                except ValueError:
                    pass
            raise SystemExit(error)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="run just " + ", ".join(QUICK))
    parser.add_argument("--out", type=Path, help="save fresh output files in a new directory")
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable Python assertions (remove -O and unset PYTHONOPTIMIZE)")
    if args.out:
        args.out.mkdir(parents=True)
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               OMP_NUM_THREADS="1", PYTHONIOENCODING="utf-8")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in QUICK if args.quick else FULL:
            start = time.monotonic()
            if name in ("twins", "wrap"):
                binary = work / name
                subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                                HERE / (name + ".cpp"), "-o", binary], cwd=work, check=True)
                command = [binary]
            else:
                command = [sys.executable, HERE / (name + ".py")]
            # predict.py reads the freshly counted wrap.csv in this directory.
            result = work / (name + (".csv" if name == "wrap" else ".txt"))
            with result.open("wb") as stream:
                subprocess.run(command, cwd=work, env=env, stdout=stream, check=True)
            if args.out:
                shutil.copyfile(result, args.out / result.name)
            compare(result)
            print(f"PASS  {result.name:<20} {time.monotonic() - start:6.1f} s", flush=True)


if __name__ == "__main__":
    main()
