from common import ROOT,BANDS,strip,require
import subprocess as sp,sys,os,json,time,hashlib,argparse,tempfile
os.chdir(ROOT)
parser=argparse.ArgumentParser()
parser.add_argument('ids',nargs='*',type=int)
parser.add_argument('--all',action='store_true')
parser.add_argument('--verify',action='store_true')
parser.add_argument('--seed',type=int,default=0)
parser.add_argument('--demo',action='store_true')
a=parser.parse_args()
ids=list(range(36)) if a.all else a.ids or [0]
require(all(0<=i<36 for i in ids) and 0<=a.seed<2**32)
local=ROOT/'local';local.mkdir(exist_ok=True)
out=ROOT/('demo' if a.demo else 'return');out.mkdir(exist_ok=True)
def tool(name):
    exe=local/(name+('.exe' if os.name=='nt' else ''))
    if not exe.exists() or any(x.stat().st_mtime>exe.stat().st_mtime for x in (ROOT/(name+'.cpp'),ROOT.parent/'proof/widths.cpp')):
        sp.run(['g++','-O3','-std=c++17',name+'.cpp','-o',exe],check=True)
    return exe
check=tool('replay')
if not a.verify: gen=tool('export')
def run(i):
    lo,hi,cs=BANDS[i];L=20*lo//23
    start=time.monotonic()
    dest=out/f'B{i:02d}';dest.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=local) as tmp:
        cat=os.path.join(tmp,'cat')
        with open(cat,'w',encoding='ascii',newline='\n') as f:
            for c in cs:print(*c,0,*sorted(strip(c,lo,hi)[1]),file=f)
        args=[cat,str(L),str(hi),str(i)]
        if not a.verify and not (dest/'ok.json').exists():
            sp.run([gen,*args,tmp,str(a.seed)],check=True)
            data=json.loads(sp.check_output([check,*args,tmp]))
            for name in ['prefix.txt','tail.bin']:os.replace(os.path.join(tmp,name),dest/name)
        else:data=json.loads(sp.check_output([check,*args,dest]))
    require(data['widths']==hi-L+1)
    data['sha256']={name:hashlib.sha256((dest/name).read_bytes()).hexdigest() for name in ['prefix.txt','tail.bin']}
    report=dest/'ok.json'
    if report.exists():require(json.loads(report.read_text())==data,'digest mismatch')
    elif a.verify:raise ValueError('missing ok.json')
    else:report.write_text(json.dumps(data,indent=2))
    print(i,data['widths'],data['prefixes'],'OK',round(time.monotonic()-start,2),flush=True)
    return data['widths']
total=sum(run(i) for i in ids)
if a.all:require(total==3594455040)
print('verified widths',total)

