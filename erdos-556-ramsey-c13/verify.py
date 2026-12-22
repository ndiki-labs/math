"""Replay the selected C13 mathematical checks; no private receipts are used."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse,json,subprocess,sys
from certificat import certificate

ROOT=Path(__file__).resolve().parent
REPLAYS=[('verifier-c13-bloc36-pontage.py',[],None),
 ('verifier-c13-ordre37-39.py',[],'certificat-c13-ordre37-39.json'),
 ('verifier-c13-ordre49-ancre-commune.py',['1'],'certificat-c13-ordre49-ancre-commune.json'),
 ('verifier-c13-ordre49-cordes-par-groupes.py',[],'certificat-c13-ordre49-cordes-par-groupes.json')]
def replay(spec):
 script,args,expected_name=spec
 run=subprocess.run([sys.executable,'-B',script,*args],cwd=ROOT/'preuve',capture_output=True,text=True,check=True)
 value=json.loads(run.stdout)
 if expected_name is None:
  assert value['long_witness_count']==5
  assert sum(r['exceptional_holes'] for r in value['parity'])==13
 else:
  document=json.loads((ROOT/'preuve'/expected_name).read_text());expected=document.get('replay',document)
  if args:
   marks={int(a) for a in args}
   expected={**expected,**{key:[r for r in expected[key] if r['marked'] in marks] for key in ['excluded','residual']}}
  assert value==expected,script
 return {'script':script,'result':'PASS','comparison':'JSON value comparison with frozen reference'}
def main():
 if sys.flags.optimize:raise SystemExit('Run without -O: assertions are part of these mathematical controls.')
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--terminal-profiles',action='store_true',help='Include the two final profile calculations')
 parser.add_argument('--integrity-only',action='store_true')
 args=parser.parse_args();manifest=json.loads((ROOT/'MANIFEST.json').read_text())
 names={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name not in ['MANIFEST.json','FILES.sha256']}
 assert names=={r['path'] for r in manifest['files']}
 for row in manifest['files']:
  p=Path(row['path']);assert not p.is_absolute() and '..' not in p.parts
  assert sha256((ROOT/p).read_bytes()).hexdigest()==row['sha256'],str(p)
 print(json.dumps({'integrity':'PASS','files':len(names)}),flush=True)
 if args.integrity_only:return
 assert json.loads(json.dumps(certificate()))==json.loads((ROOT/'certificat-exact.json').read_text())
 tests=REPLAYS if args.terminal_profiles else REPLAYS[:2]
 with ThreadPoolExecutor(max_workers=2) as pool:
  for result in pool.map(replay,tests):print(json.dumps(result),flush=True)
 print(json.dumps({'status':'PASS','scope':'K48 witness counts, K49 block budgets, terminal profile handoffs and selected arithmetic replays',
  'written_graph_proof_certified':False,'private_receipt_used':False,'lean_master_verification':False}),flush=True)
if __name__=='__main__':main()
