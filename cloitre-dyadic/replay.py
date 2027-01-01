"""Private full or reduced replay with a previously populated LEAN_PATH, under lean 4.33.1."""
import tempfile,subprocess,hashlib,os,sys,shutil,re,json,time
from pathlib import Path
src=Path(__file__).resolve().parent
mode=sys.argv[1]
assert mode in ('full','reduced') and __debug__
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in subprocess.check_output(['lean','--version'],text=True)
assert os.environ.get('LEAN_PATH')
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
with tempfile.TemporaryDirectory() as w:
 d=Path(w)
 shutil.copytree(src/'source/anc',d,dirs_exist_ok=True,ignore=shutil.ignore_patterns('.lake','*.olean'))
 shutil.copyfile(src/'Control.lean',d/'Control.lean')
 for f,sha in [('Proof.lean','9c0aecd7467721651d3c64ef5753d0a77a5bde6faef3245724c7d4a7f6cd6112'),('OMAStatements/S_oeis_a000170.lean','6c695865b29a81062cd5ba6b2b2824e3db2ad7ab1d9f85547beb275f8c65ccb3')]:
  assert hashlib.sha256((d/f).read_bytes()).hexdigest()==sha
 if mode=='reduced':
  imports='\n'.join(l for l in (d/'Proof.lean').read_text().splitlines() if l.startswith('import Mathlib.'))
  for f in ['OMAStatements/S_oeis_a000170.lean','Referencia.lean']:
   p=d/f
   p.write_text(p.read_text().replace('import Mathlib\n',imports+'\n',1))
 os.environ['LEAN_PATH']=str(d)+os.pathsep+os.environ['LEAN_PATH']
 logs=''
 for mod in ['OMAStatements/S_oeis_a000170','Proof','Referencia','Dos','Puente','DyadicBound','Endpoints','Inspect','Control']:
  cmd=['lean','-o',mod+'.olean',mod+'.lean'] if mod not in ['Endpoints','Inspect','Control'] else ['lean',mod+'.lean']
  start=time.monotonic()
  r=subprocess.run(cmd,cwd=d,capture_output=True,text=True)
  log=r.stdout+r.stderr
  (out/(mod.replace('/','_')+'.log')).write_text(log)
  print(cmd,r.returncode,round(time.monotonic()-start,2),flush=True)
  if mod=='Control':
   assert r.returncode==1 and 'type mismatch' in log.lower()
  else:
   assert r.returncode==0
   logs+=log
 roots=dict(re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$",logs,re.M))
 for key in ['Reviewed.negative','Reviewed.quantitative','Reviewed.bound','OMA.disproof','Puente.limsup','Puente.positiva','Puente.razon','Puente.predicado','Puente.recuento','Puente.enunciado','Puente.refutacion','Puente.dyadicBound','Puente.prefactor','Cloitre.sharp_surplus','Cloitre.entropyUpper','Cloitre.referenceLift']:
  assert key in roots and set(roots[key].split(', '))<={'propext','Quot.sound','Classical.choice'},key
 (out/'axioms.json').write_text(json.dumps(roots,indent=2))
