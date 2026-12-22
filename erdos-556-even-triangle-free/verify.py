# SPDX-FileCopyrightText: 2026 Christian Hissibini
# SPDX-License-Identifier: MIT
"""Verify the standalone triangle-free preprint materials."""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys
ROOT=Path(__file__).resolve().parent
def main():
 if sys.flags.optimize:raise SystemExit('Use Python without -O: assertions are required.')
 parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--integrity-only',action='store_true');args=parser.parse_args()
 manifest=json.loads((ROOT/'MANIFEST.json').read_text())
 actual={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and '__pycache__' not in p.parts and p.name not in ['MANIFEST.json','FILES.sha256']}
 assert actual=={row['path'] for row in manifest['files']},'File selection differs from manifest'
 for row in manifest['files']:
  p=Path(row['path']);assert not p.is_absolute() and '..' not in p.parts
  assert hashlib.sha256((ROOT/p).read_bytes()).hexdigest()==row['sha256'],str(p)
 print(json.dumps({'integrity':'PASS','files':len(actual)}),flush=True)
 if args.integrity_only:return
 result=subprocess.run([sys.executable,'-B',str(ROOT/'proof/check_algebra.py')],cwd=ROOT,capture_output=True,text=True,check=True)
 value=json.loads(result.stdout);assert value==json.loads((ROOT/'proof/expected-result.json').read_text()),'Mathematical output differs from reference'
 print(json.dumps(value,sort_keys=True),flush=True)
if __name__=='__main__':main()
