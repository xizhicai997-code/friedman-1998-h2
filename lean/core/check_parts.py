"""Run the 80 Lean checks. No external computation supplies a truth value to Lean."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import os,time,subprocess,sys
here=Path(__file__).resolve().parent
os.chdir(here)
def check(i):
 name=f'Part{i:02}'
 t=time.monotonic()
 p=subprocess.run(['lean','-j1','-s65536','-o',name+'.olean',name+'.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 return i,p.returncode,p.stdout.decode('utf8','replace'),time.monotonic()-t
jobs=int(os.environ.get("LEAN_WORKERS","3"))
with open('parts.log','w',encoding='utf8') as log,ThreadPoolExecutor(jobs) as pool:
 fs=[pool.submit(check,i) for i in range(80)]
 passed=0
 for f in as_completed(fs):
  i,code,s,dt=f.result()
  start=max(500,i*100000)
  msg=f'Part{i:02} [{start},{(i+1)*100000}) exit={code} {dt:.2f}s'
  print(msg,file=log,flush=True)
  if s:print(s[:2000],file=log,flush=True)
  if code:
   for ff in fs:ff.cancel()
   sys.exit(1)
  passed+=1
  if passed%10==0:print(passed,'of 80 complete',flush=True)
 print('All 80 Lean modules compiled.',file=log)

