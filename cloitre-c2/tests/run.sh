#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 -V
for test in check.py projection.py owner.py centering.py drift.py stress.py; do
    echo "$test"
    python3 -B "$test"
done
