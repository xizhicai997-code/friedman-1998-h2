"""C1 -> compact printable certificate literals. Only Lean establishes validity."""
from pathlib import Path
import os,sys,hashlib,json,struct,time,math,itertools,lzma
root=Path(__file__).resolve().parent
os.chdir(root)
ag=root.parents[1]/'certificates'
sys.path.insert(0,str(ag))
import common as c
def enc(n,d):
    assert 0<=n<64**d
    return bytes(48+((n>>(6*i))&63) for i in range(d))
def main(i):
    folder=ag/'return'/f'B{i:02d}'
    info=json.loads((folder/'ok.json').read_bytes())
    assert info['band']==i
    t,p=[(folder/k).read_bytes() for k in ['tail.bin','prefix.txt']]
    for k,data in zip(['tail.bin','prefix.txt'],[t,p]):assert hashlib.sha256(data).hexdigest()==info['sha256'][k]
    it=iter(p.splitlines())
    ver,j,n,L,R,base,sz=next(it).split()
    lo,hi,cs=c.BANDS[i]
    assert ver==b'C1' and [int(q) for q in (j,n,L,R,sz)]==[i,len(cs),20*lo//23,hi,len(t)//6]
    assert len(t)%6==0 and len(cs)<4096
    L,R,weights,mask=c.graph(i)
    gs=b'!'.join(enc(w,6)+enc(m<<1,(len(cs)+6)//6)[::-1] for w,m in zip(weights,mask))
    codes=[enc(a,2) for a in range(4096)]
    ts=b''.join(codes[a] for a, in struct.iter_unpack('<H',t))
    start=L;chunks=[]
    for block in it:
        a,b,m=map(int,block.split())
        assert a==start<=b<=R;start=b+1
        lines=[str(b+1-a).encode()]
        for _ in range(m):
            k,*ids=map(int,next(it).split());assert k==len(ids)
            lines.append(b''.join(codes[x] for x in ids))
        chunks.append(b'#'.join(lines))
    assert start==R+1
    ps=b'!'.join(chunks)
    name=f'B{i:02}'
    # separate graph data so structural checks do not have to import the replay data
    def emit(f,stmt):
        (root/f).write_text(stmt,encoding='utf8')
    emit('G'+name+'.lean',f'''import Fast
namespace {name}
def gs := "{gs.decode().replace(chr(92),chr(92)*2)}"
end {name}
''')
    args=f"{L} {R} {base.decode()} gs ts ps"
    emit('C'+name+'.lean',f'''import G{name}
namespace {name}
def ts := r#"{ts.decode()}"#
def ps := r#"{ps.decode()}"#
theorem checked : Fast.replay {args} = true := by native_decide
end {name}
''')
    print(name, L, R,len(gs),len(ts),len(ps),flush=True)
if __name__=='__main__':
    for k in sys.argv[1:]:main(int(k))

