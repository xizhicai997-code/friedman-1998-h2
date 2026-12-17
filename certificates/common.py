"""Derive the arithmetic strip sizes from the submitted tiles. Uses Python 3.12 only."""
from pathlib import Path
import json,lzma,math,itertools
ROOT=Path(__file__).resolve().parent
with lzma.open(ROOT.parent/'proof'/'bands.json.xz') as f: BANDS=json.load(f)[0]
with lzma.open(ROOT.parent/'proof'/'blocks.json.xz') as f: _,rows,spares=json.load(f)
H={int(a):max(h for h,t in tab.values()) for a,tab in rows.items()}
P={(u,v):sorted(set(t[2] for t in ts)) for u,v,ts in spares}
def require(ok,why='invalid data'):
    if not ok: raise ValueError(why)
def strip(c,lo,hi):
    w=math.prod(c)
    require(c==sorted(set(c)) and all(math.gcd(u,v)==1 for u,v in itertools.combinations(c,2)))
    require(0<w<lo and sum((w//u)*H[u] for u in c)<lo+w)
    k=max(0,hi//w-2)
    pairs=[p for p in itertools.combinations(c,2) if p in P][:k]
    require(len(pairs)==k)
    sizes={w}
    for u in c:
        z=range(w//u,w,w//u)
        require(sizes.isdisjoint(z))
        sizes.update(z)
    for u,v in pairs:
        z=[w//(u*v)*t for t in P[u,v]]
        require(sizes.isdisjoint(z))
        sizes.update(z)
    return w,sizes
def graph(i):
    lo,hi,cs=BANDS[i]
    n=len(cs)
    bad=[0]*n
    weights=[]
    holders={}
    for j,c in enumerate(cs):
        w,S=strip(c,lo,hi)
        weights.append(w)
        z=1<<j
        a=0
        for s in S:
            b=holders.get(s,0)
            a|=b
            holders[s]=b|z
        bad[j]=a|z
        while a:
            b=a&-a
            bad[b.bit_length()-1]|=z
            a-=b
    return 20*lo//23,hi,weights,bad
def greedy(order,bad):
    blocked=0
    selected=[]
    for i in order:
        if (blocked>>i)&1: continue
        selected.append(i)
        blocked|=bad[i]
    return selected

