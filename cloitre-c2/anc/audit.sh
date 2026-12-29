#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
lean --version
lake build
lake env lean Audit.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mapfile -t roots < roots.txt
lake env leanexport Cloitre -- "${roots[@]}" > "$tmp/proof.ndjson"
# Require all named roots in the export. Adapted from G2.2 formal/verify.py.
python3 - "$tmp/proof.ndjson" <<'PYTHON'
import json
from pathlib import Path
import sys
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def exported(path, targets):
    names, thms, axioms = {0: ''}, set(), set()
    with path.open() as stream:
        meta = json.loads(next(stream))['meta']
        for line in stream:
            node = json.loads(line)
            if 'in' in node:
                part = node.get('str', node.get('num'))
                pre = names[part['pre']]
                tail = part.get('str', str(part.get('i')))
                names[node['in']] = (pre+'.' if pre else '') + tail
            elif 'thm' in node:
                thms.add(names[node['thm']['name']])
            elif 'axiom' in node:
                axioms.add(names[node['axiom']['name']])
    require(set(targets) <= thms, sorted(set(targets) - thms))
    require(axioms == set(ALLOWED), f'exported axioms {axioms}')
    return meta


roots = Path("roots.txt").read_text().split()
exported(Path(sys.argv[1]),roots)
print("Confirmed roots and axiom set in exported terms", roots)
PYTHON
cd "$tmp"
leanchecker --from-export proof.ndjson
cat > audit.json <<'FILE'
{"use_stdin":false, "export_file_path":"proof.ndjson",
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"num_threads":2,"nat_extension":true,
 "string_extension":true,"pp_to_stdout":true,"pp_declars":[],
 "print_success_message":true}
FILE
nanoda_bin audit.json

for checker in leanchecker-paranoid lean4lean con-leche con-ron; do
    case "$checker" in
      leanchecker-paranoid) "$checker" --silent --from-export proof.ndjson </dev/null ;;
      lean4lean) "$checker" --import proof.ndjson </dev/null ;;
      *) "$checker" proof.ndjson </dev/null ;;
    esac
    echo "$checker accepted the export"
done
