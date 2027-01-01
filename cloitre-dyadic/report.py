from pathlib import Path
import os,json,hashlib,subprocess
t=Path(os.environ['RUNNER_TEMP'])
roots=[json.loads((t/name/'axioms.json').read_text()) for name in ['full','reduced']]
assert roots[0]==roots[1] and 'Reviewed.quantitative' in roots[0]
r={'repository':os.environ['GITHUB_REPOSITORY'],'commit':os.environ['GITHUB_SHA'],'attempt':os.environ['GITHUB_RUN_ATTEMPT'],'run_id':os.environ['GITHUB_RUN_ID'],'mode':'pinned-kernel-two-builds','outcome':'passed','lean':subprocess.check_output(['lean','--version'],text=True),'axioms':roots[0],'sources':(t/'sources').read_text().splitlines(),'logs':{str(f.relative_to(t)):hashlib.sha256(f.read_bytes()).hexdigest() for name in ['full','reduced'] for f in (t/name).glob('*.log')},'limits':'Two source builds, shared Mathlib cache. No Comparator claim or Palomar verification. No assertion about authorship, novelty or human review.'}
(t/'report.json').write_text(json.dumps(r,sort_keys=True,indent=2))
