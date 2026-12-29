"""Rebuild and audit G2.2 selected results. Adapted from the Green 97 v0.4 verifier.

Python >= 3.10. Use --compat for the extra Lean 4.33.1 build. The default checks
include the exported proof terms with Lean and nanoda. No network required.
"""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re

import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = ["G2."+m for m in "Base Lists Markers Pinsker Occurrence Cost Middle Tail Exposure Uniform Chain Budget Endpoint Queens Ordinary Limit Envelope Tests".split()] + ["Targets"]
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']
DECLS = """G2.Envelope.Sandwich G2.Ordinary.line G2.Limit.TransferAt G2.Limit.Vanishes G2.Limit.RelativeAtInfinity
G2.Endpoint.gap G2.Endpoint.block G2.Budget.constant7 G2.word G2.joint G2.raw G2.occ G2.Sparse G2.LogLaw G2.ExpLink G2.History
G2.Marker.Stage G2.Marker.Stage.condEvent G2.Ledger G2.OnFamilies G2.Admissible G2.Setting G2.constant8 G2.tailMass
G2.Chain.Step G2.Chain.Flow G2.Chain.Step.delta G2.Queens.a G2.Queens.label G2.Queens.along G2.Queens.weight""".split()
KEYS = """G2.Envelope.factors G2.Envelope.toTransfer G2.Envelope.finiteError G2.Envelope.transfer
G2.Ordinary.linearity G2.Ordinary.orientation G2.Ordinary.diagonals_iff G2.Ordinary.placement_iff G2.Ordinary.crossing G2.Ordinary.noTwoOwners G2.Ordinary.classWitness
G2.Limit.weightedGap G2.Limit.finiteError G2.Limit.scaledTolerance G2.Limit.transfer
G2.Budget.upperFromChain Targets.spectral G2.Endpoint.contraction G2.Budget.lemma7Scaled G2.Budget.lemma7 G2.Budget.ledger G2.Budget.absorb Targets.oneList Targets.manyLists Targets.feasibility G2.lemma8Exposure G2.lemma8Polynomial
G2.Chain.identity15 G2.Chain.cells15 G2.Chain.Step.bayes G2.Chain.Example.twoFlow G2.History.tests G2.Marker.owner_tests G2.eventKL G2.infoBound G2.localCost G2.conditional8
G2.selectStage G2.Queens.witness G2.Queens.diagonalClass G2.Example.zeroFamily G2.Example.supportTest
G2.Example.repeatedCheck G2.Marker.Example.test""".split()


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def theorem_names(src):
    # All user theorems in the current sources are named with 'theorem'.
    cleaned = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', src)
    require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|partial|lemma)\b',
                          cleaned), 'review the source scan')
    ns, answer = [], []
    for line in cleaned.splitlines():
        terms = line.split()
        if not terms:
            continue
        if terms[0] == 'namespace':
            ns.append(terms[1])
        elif terms[0] == 'end':
            require(ns.pop() == terms[1], 'namespace')
        elif terms[0] == 'theorem':
            answer.append('.'.join(ns + [terms[1]]))
    require(len(answer) == len(re.findall(r'\btheorem\b', cleaned)), 'unrecognized theorem declaration')
    return answer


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


def audit(w, args):
    env = dict(os.environ, LEAN_PATH=str(w), LEAN_NUM_THREADS='3', LEAN_ABORT_ON_PANIC='1')
    report = []

    def say(s):
        print(s, flush=True)
        report.append(s)

    def save(name, value):
        if args.out:
            (args.out/name).write_text(value, encoding='utf-8')

    def run(*cmd, target=None):
        proc = sp.run(cmd, cwd=w, env=env, stdout=target if target else sp.PIPE,
                      stderr=sp.PIPE, text=True, encoding='utf-8')
        out = (proc.stdout or '') + proc.stderr
        require(proc.returncode == 0 and not re.search(r'(warning:|error:|sorryAx|panic!)', out, re.I),
                f'{cmd[0]} returned {proc.returncode}\n{out[-3500:]}')
        return out

    version = run('lean', '--version').strip()
    say(version)
    required = (ROOT/'lean-toolchain').read_text().strip().split(':v')[1]
    if args.compat: required = '4.33.1'
    require('version '+required+',' in version, 'expected Lean '+required)
    sources = {m: ROOT/(m.replace(".", "/")+".lean") for m in MODULES}
    (w/"G2").mkdir()
    require({p.relative_to(ROOT) for p in ROOT.rglob('*.lean')} == {p.relative_to(ROOT) for p in sources.values()},
            'unexpected module set')
    titles, checksums = [], []
    for mod in MODULES:
        src = sources[mod]
        content = src.read_bytes()
        checksums.append(hashlib.sha256(content).hexdigest()+'  '+src.relative_to(ROOT).as_posix())
        rel = str(src.relative_to(ROOT))
        (w/rel).write_bytes(content)
        ts = theorem_names(content.decode())
        titles += ts
        run('lean', '-j3', '-o', rel[:-5]+'.olean', rel)
        say(f'{mod}   {len(ts)} theorems   compiled')
    require(len(titles) == len(set(titles)) and set(KEYS) <= set(titles), 'theorem roster')
    save('sources.sha256', '\n'.join(checksums)+'\n')
    imports = 'import G2.Tests\nimport Targets\n'
    queries = imports + ''.join('#print axioms '+n+'\n' for n in titles)
    (w/'ProjectAudit.lean').write_text(queries, encoding='utf-8')
    log = run('lean', '-j3', '-o', 'ProjectAudit.olean', 'ProjectAudit.lean')
    save('axioms.txt', log)
    records = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        require(m, 'unexpected message '+line)
        ax = m[2].split(', ') if m[2] else []
        require(set(ax) <= set(ALLOWED), line)
        records[m[1]] = tuple(sorted(ax))
    require(len(log.splitlines()) == len(records) == len(titles) and set(records) == set(titles), 'audit coverage')
    say(f'{len(titles)} theorem roots across {len(MODULES)} modules')
    for ax, count in sorted(collections.Counter(records.values()).items()):
        say(f'{count} roots with axioms {ax}')
    pp = imports + ''.join('#print '+d+'\n' for d in DECLS) + ''.join('#check '+d+'\n' for d in KEYS)
    (w/'Statements.lean').write_text(pp, encoding='utf-8')
    save('statements.txt', run('lean', '-j3', 'Statements.lean'))
    detailed = imports + ''.join('#print '+d+'\n' for d in ['G2.Endpoint.contraction','G2.Budget.lemma7Scaled','G2.lemma8Exposure','G2.lemma8Polynomial','G2.Queens.diagonalClass','G2.Chain.identity15','G2.Ordinary.placement_iff','G2.Ordinary.noTwoOwners','G2.Limit.transfer','G2.Envelope.transfer'])
    (w/'Inspect.lean').write_text(detailed, encoding='utf-8')
    save('proofs.txt',run('lean','-j3','Inspect.lean'))
    if args.compat or args.lean_only:
        say('Source compilation, target and axiom checks only.')
        say('PASS')
        save('run.txt','\n'.join(report)+'\n')
        return
    say(run('leanchecker', '--fresh', '--verbose', 'ProjectAudit').strip())
    if not args.lean_only:
        xp = w/'proof.ndjson'
        with xp.open('wb') as stream:
            run('leanexport', 'ProjectAudit', '--', *titles, target=stream)
        meta = exported(xp, titles)
        say(json.dumps(meta, sort_keys=True))
        say(f'All {len(titles)} named theorem roots occur as theorem declarations in this export.')
        say(f'Exported axioms match {ALLOWED}.')
        say(run('leanchecker', '--from-export', xp.name).strip())
        config = dict(use_stdin=False, export_file_path=xp.name, permitted_axioms=ALLOWED,
                      unpermitted_axiom_hard_error=True, num_threads=3, nat_extension=True,
                      string_extension=True, pp_to_stdout=True, pp_declars=[], print_success_message=True)
        (w/'config.json').write_text(json.dumps(config))
        say(sp.run(['nanoda_bin', '--help'], text=True, capture_output=True, check=True).stdout.splitlines()[0])
        msg = run('nanoda_bin', 'config.json')
        require(re.search(r'Checked \d+ declarations with no errors', msg), msg[-1000:])
        say(msg.strip())
    say('PASS')
    save('run.txt', '\n'.join(report)+'\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-only', action='store_true', help='only compile and check the statement and axiom list')
    parser.add_argument('--compat',action='store_true',help='Compile and audit under Lean 4.33.1 only, no external checker.')
    parser.add_argument('--out', type=Path, help='place text records into a new directory')
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(exist_ok=False, parents=True)
    if args.out: args.out = args.out.resolve()
    with tempfile.TemporaryDirectory() as name:
        audit(Path(name), args)
