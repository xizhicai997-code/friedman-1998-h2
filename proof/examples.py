"""Reconstruct three specific examples from the finite data, then check every coordinate."""
from verify import *
S,A,B=data('blocks.json.xz')
bins,fix,extras=data('bands.json.xz')
B={(u,v):t for u,v,t in B}
def band(C,H):
    W=math.prod(C)
    result=[]
    y=0
    def put(q,T):
        for x,z,d in T:result.append((q*x,y+q*z,q*d))
    for u in C:
        q=W//u
        r=H*pow(q,-1,u)%u
        if r:
            h,T=A[str(u)][str(r)]
            put(q,T)
            y+=q*h
    require(y<=H and (H-y)%W==0)
    for _ in range(2):
        if y<H:
            result.append((0,y,W))
            y+=W
    for u,v in combinations(C,2):
        if y<H and (u,v) in B:
            put(W//(u*v),B[u,v])
            y+=W
    require(y==H)
    return W,result
def assemble(X,Y,rows):
    x=0
    T=[]
    for c in rows:
        w,t=band(c,Y)
        T.extend((x+i,j,d) for i,j,d in t)
        x+=w
    require(x==X)
    return T
def split(n,a,b):
    r=a*(n*pow(a,-1,b)%b)
    d=a*b
    return r+d*((n-2*r+d)//(2*d))
def children(n):
    p,q,r,s=GROUPS[0]
    x=split(n,p*q,r*s)
    y=split(n,p*r,q*s)
    return [(0,0,x,y,p),(0,y,x,n-y,q),(x,0,n-x,y,r),(x,y,n-x,n-y,s)]
def large(n,recipes):
    T=[]
    for (x,y,w,h,p),rows in zip(children(n),recipes):
        a,b=sorted([w//p,h//p])
        require(w%p==h%p==0)
        U=assemble(a,b,rows)
        if w>h:U=[(j,i,s) for i,j,s in U]
        T.extend((x+p*i,y+p*j,p*s) for i,j,s in U)
    return T
if __name__=='__main__':
    records={}
    for n in (22,5506199,2000000000):
        if n==22:T=S['22']
        elif n==5506199:T=assemble(n,n,fix[str(n)])
        else:T=large(n,json.loads((ROOT/'example2b.json').read_text()))
        V=tiles(n,n,T)
        require(n not in V)
        records[n]=T
        print(n,len(T),len(V),max(Counter(z for x,y,z in T).values()),sum(z*z for x,y,z in T))
    if '--save' in sys.argv:
        (ROOT/'examples.json').write_text(json.dumps(records,separators=(',',':')))
