from pathlib import Path
import os,time,sys,subprocess,concurrent.futures
base=Path(__file__).resolve().parent
core=base.parent/'core'
os.chdir(base)
lp=[str(base),str(core)]
if os.environ.get('LEAN_PATH'):lp.append(os.environ['LEAN_PATH'])
os.environ['LEAN_PATH']=os.pathsep.join(lp)
plugin_ext='.dll' if os.name=='nt' else ('.dylib' if sys.platform=='darwin' else '.so')
fast_plugin=base/f'Fast{plugin_ext}'
def lean(mod,fast):
    args=['lean','-j1','-s65536']
    if fast and fast_plugin.exists():args+=[f'--plugin=./Fast{plugin_ext}']
    subprocess.run(args+['-o',mod+'.olean',mod+'.lean'],check=True)
def job(i):
    t=time.monotonic()
    name=f'B{i:02}'
    if not (base/('C'+name+'.lean')).exists():
        subprocess.run([sys.executable,'prepare.py',str(i)],check=True,stdout=subprocess.DEVNULL)
    lean('G'+name,False)
    start=time.monotonic()
    lean('C'+name,True)
    return f'{name} OK graph {start-t:.2f}s replay {time.monotonic()-start:.2f}s'
if __name__=='__main__':
    order=[0,35]+list(range(1,35))
    if len(sys.argv)>1:order=list(map(int,sys.argv[1:]))
    with open('replay.log','w',encoding='utf8') as log,concurrent.futures.ThreadPoolExecutor(int(os.getenv('JOBS','3'))) as pool:
        fut=[pool.submit(job,i) for i in order]
        try:
            for f in concurrent.futures.as_completed(fut):
                print(f.result(),file=log,flush=True)
                print(f.result(),flush=True)
        except BaseException:
            for f in fut:f.cancel()
            raise
