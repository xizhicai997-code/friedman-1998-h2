"""Find compatible strip lists for concrete tests. The Lean verifier ignores search history."""
import json,lzma,itertools,math,random,sys,pathlib
here=pathlib.Path(__file__).resolve().parent
src=here.parent/'Friedman1998'
B,gaps,extras=json.load(lzma.open(src/'bands.json.xz'))
Z,R,F=json.load(lzma.open(src/'blocks.json.xz'))
M={int(a):max(h for h,t in rows.values()) for a,rows in R.items()}
pairs={(u,v):i for i,(u,v,t) in enumerate(F)}
def prep(c,top):
 w=math.prod(c)
 pp=[p for p in itertools.combinations(c,2) if p in pairs][:max(0,top//w-2)]
 assert len(pp)==max(0,top//w-2)
 sizes={w}
 for a in c:sizes.update(range(w//a,w,w//a))
 for u,v in pp:sizes.update(z[2]*(w//(u*v)) for z in F[pairs[u,v]][2])
 return (w,sizes,pp)
def pick(j=0):
 low,hi,seq=B[j]
 d={tuple(c):prep(c,hi) for c in seq}
 ws={w:cs for cs,(w,s,p) in d.items()}
 rng=random.Random(0)
 for i in range(100000):
  S=set();left=low;ch=[]
  for r in range(20):
   if left in ws and not S.intersection(d[ws[left]][1]):
    return ch+[ws[left]]
   c=tuple(rng.choice(seq));w,s,p=d[c]
   if left<w or S.intersection(s):continue
   ch.append(c);S.update(s);left-=w
 raise ValueError(low)
if __name__=='__main__':
 cs=pick()
 print(cs)
 for c in cs:print(c,prep(c,8800000)[0],prep(c,8800000)[2])
 (here/'test-plan.json').write_text(json.dumps(cs))

