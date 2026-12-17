"""Convert six untrusted strip choices to Lean proofs using the generic arithmetic criteria."""
from pick import *
P=math.prod
cs=json.loads((here/'test-plan.json').read_text())
assert sum(map(P,cs))==8000000
lines=['import Instances','set_option autoImplicit false','set_option maxHeartbeats 1500000',
       'set_option maxRecDepth 8192','namespace Friedman.Test']
def out(s):lines.append(s)
def prod(c):return f'(productOK {c} (by native_decide))'
for a in sorted(set(sum(cs,[]))):
 out(f'theorem tab{a} : HeightTable {a} {M[a]} := tableOK (by native_decide)')
ds='(apartOK (by native_decide))'
for i,c in enumerate(cs):
 w,_,pp=prep(c,8800000)
 def rows(part):
  a=P(part); d=w//a
  name=f'r{i}_{a}'
  if len(part)==1:
   fs=[v for v in c if v!=a]
   cap=d*M[a]
   out(f'def {name} := single {a} {d}')
   pf=f'leaf {a} {d} {M[a]} (by decide) (by decide) (by decide +kernel) {prod(fs)} tab{a}'
  else:
   l,f,cl=rows(part[:1]); r,g,cr=rows(part[1:]);cap=cl+cr
   out(f'def {name} := {l} ++ {r}')
   pf=f'RowCode.join (a := {f}) (b := {g}) (d := {d}) (by decide +kernel) {l}_ok {r}_ok {ds}'
  out(f'theorem {name}_ok : RowCode {w} {a} {d} {cap} {name} := {pf}')
  return name,a,cap
 name,_,cap=rows(c)
 old=f'b{i}_0'
 out(f'def {old} : List Nat := []')
 out(f'theorem {old}_ok : ReserveCode {w} 0 {old} := ReserveCode.zero')
 for j,(u,v) in enumerate(pp):
  fs=[a for a in c if a not in (u,v)]
  d=P(fs); assert d*u*v==w
  sizes=sorted(set(t[2]*d for t in F[pairs[u,v]][2]))
  tmp=f's{i}_{j}'
  out(f'def {tmp} : List Nat := {sizes}')
  nxt=f'b{i}_{j+1}'
  out(f'def {nxt} := {old} ++ {tmp}')
  out(f'theorem {nxt}_ok : ReserveCode {w} {j+1} {nxt} := addSpare {d} {u} {v} {tmp} {old}_ok (by decide) (by decide) {prod(fs)} (by native_decide) {ds}')
  old=nxt
 out(f'def sizes{i} := {w} :: ({name} ++ {old})')
 out(f'''theorem strip{i} : StripCode 8000000 8800000 {w} sizes{i} :=
  ⟨{cap},{len(pp)},{name},{old},{name}_ok,{old}_ok,by decide,by decide,by decide,by decide,
    {prod(c)},{ds},by native_decide,by native_decide,rfl⟩''')
old='endSizes'
out('def endSizes : List Nat := []')
out('theorem endSizes_ok : WidthSum 8000000 8800000 0 endSizes := WidthSum.zero')
for i in reversed(range(len(cs))):
 nxt=f'total{i}'
 w=sum(map(P,cs[i:]))
 out(f'def {nxt} := sizes{i} ++ {old}')
 out(f'theorem {nxt}_ok : WidthSum 8000000 8800000 {w} {nxt} := WidthSum.add strip{i} {old}_ok {ds}')
 old=nxt
out('''
theorem family (h : Nat) (lo : 8000000 ≤ h) (hi : h ≤ 8800000) :
    Tiled 8000000 h (Safe 0) :=
  (widthSound total0_ok lo hi).weaken (fun _ a => a.2)
theorem square8M : Square 8000000 :=
  (family 8000000 (by decide) (by decide)).weaken (fun _ _ => trivial)
#check family
#check square8M
#print axioms family
end Friedman.Test''')
(here/'Family.lean').write_text('\n'.join(lines)+'\n',encoding='utf8')

