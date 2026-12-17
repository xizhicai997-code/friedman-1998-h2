"""Check all small squares, strip data, medium rectangles and recursive constants."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import math, json, lzma, sys, subprocess, tempfile, shutil, os
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor
ROOT = Path(__file__).resolve().parent
GROUPS = [(97,101,103,107),(197,199,211,223),(401,409,419,421),
          (809,811,821,823),(1601,1607,1609,1613),(3203,3209,3217,3221),
          (6421,6427,6449,6451)]
P = math.prod(math.prod(g) for g in GROUPS)
def require(value, detail='invalid certificate'):
    if not value:
        raise ValueError(detail)

def constants():
    primes = [p for g in GROUPS for p in g]
    require(len(set(primes))==28)
    for p in primes:
        require(all(p%i for i in range(2,math.isqrt(p)+1)))
    total=F(0)
    for j,g in enumerate(GROUPS):
        require(all(97*2**j<=p<194*2**j for p in g))
        total+=F(math.prod(g),1840000000*150**j)
    total+=F(194**4,1840000000)*F(16,150)**7/(1-F(16,150))
    require(total<F(67,1000) and (1+total)/(1-total)<F(23,20))
    require((1840000000-math.prod(GROUPS[0]))//214>=8000000)
    require(F(933,1000)*1840000000*75/388>8000000)
    print('Bound for sum of distortions',float(total),flush=True)

def tiles(w,h,T):
    """Integer area, pairwise separation, containment and multiplicities."""
    sides=Counter()
    for i,(x,y,z) in enumerate(T):
        require(all(type(v)==int for v in (x,y,z)))
        require(z>=1 and 0<=x<=w-z and 0<=y<=h-z)
        for u,v,d in T[:i]:
            require(x+z<=u or u+d<=x or y+z<=v or v+d<=y)
        sides[z]+=1
    require(sum(z*z*c for z,c in sides.items())==w*h)
    require(max(sides.values())<=2)
    return set(sides)

def data(name):
    with lzma.open(ROOT/name,'rt') as fp:
        return json.load(fp)

def load():
    small,A,B=data('blocks.json.xz')
    bands,gaps,extras=data('bands.json.xz')
    require(sorted(map(int,small))==list(range(22,500)))
    for n,T in small.items():
        require(max(tiles(int(n),int(n),T))<int(n))
    maxh={}
    for v,rows in A.items():
        v=int(v)
        require(22<=v<=92 and sorted(map(int,rows))==list(range(1,v)))
        for r,(h,T) in rows.items():
            require(h>0 and h%v==int(r) and max(tiles(v,h,T))<v)
        maxh[v]=max(h for h,T in rows.values())
    actual={}
    for u,v,T in B:
        S=tiles(u*v,u*v,T)
        require(all(t%u and t%v and t<12416 and math.gcd(t,P)==1 for t in S))
        actual[u,v]=S
    reserves={}
    for u,v,s in extras:
        require(actual[u,v]<=set(s))
        reserves[u,v]=s
    print('Checked %d small squares, %d elementary rectangles and %d reserve squares' %
          (len(small), sum(map(len,A.values())),len(B)),flush=True)
    return bands,gaps,maxh,reserves

def strip(seq,L,H,maxh,reserves):
    """Disjoint support within a strip follows from coprimality (see proof)."""
    a=math.prod(seq)
    require(len(seq) in (3,4,5) and len(set(seq))==len(seq) and a<500000000)
    pairs=[]
    for u,v in combinations(seq,2):
        require(u<v and math.gcd(u,v)==1)
        if (u,v) in reserves:
            pairs.append((u,v))
    require(sum(maxh[u]*(a//u) for u in seq)-a<L)
    k=max(0,H//a-2)
    require(k<=len(pairs))
    used={a}
    for u in seq:
        used.update(range(a//u,a,a//u))
    for u,v in pairs[:k]:
        f=a//(u*v)
        used.update(f*z for z in reserves[u,v])
    require(max(used)==a)
    return a,used

def audit(d,run_widths=True,run_small=True):
    constants()
    bins,fix,M,E=load()
    for s,C in fix.items():
        n=int(s)
        require(500<=n<8000000)
        total=0
        used=set()
        for seq in C:
            b,sizes=strip(seq,n,n,M,E)
            require(b<n and not used.intersection(sizes))
            used.update(sizes)
            total+=b
        require(total==n)
    print('Checked individual gap constructions',len(fix),flush=True)
    ext='.exe' if os.name=='nt' else ''
    def build(stem):
        exe=d/(stem+ext)
        subprocess.run(['g++','-std=c++17','-O3','-fopenmp',str(ROOT/(stem+'.cpp')),'-o',str(exe)],check=True)
        return str(exe)
    if run_small:
        exe=build('small')
        with lzma.open(ROOT/'rectangles.txt.xz','rb') as s, open(d/'rows','wb') as t:
            shutil.copyfileobj(s,t)
        subprocess.run([exe,str(d/'rows'),*fix.keys()],check=True)
    if not run_widths:
        return
    exe=build('widths')
    def worker(i,lo,hi,C):
        src=d/('block%d'%i)
        with src.open('w') as fp:
            for seq in C:
                b,S=strip(seq,lo,hi,M,E)
                print(*seq,0,*sorted(S),file=fp)
        L=lo*20//23
        require(0<len(C)<5000 and 0<L<=hi<=2116000000)
        log=subprocess.run([exe,str(src),str(L),str(hi),'16000','3'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        print('Block',i,lo,hi,log.stdout.strip().splitlines()[-1],flush=True)
        log.check_returncode()
        src.unlink()
        return hi-L+1
    nxt=8000000
    jobs=[]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for i,(lo,hi,C) in enumerate(bins):
            require(lo==nxt and lo<=hi)
            nxt=hi+1
            jobs.append(pool.submit(worker,i,lo,hi,C))
        require(nxt==2116000001)
        total=sum(job.result() for job in jobs)
    print('Widths checked over all blocks, including overlaps',total)
    print('PASS')
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        audit(Path(td),'--small-only' not in sys.argv,'--bands-only' not in sys.argv)
