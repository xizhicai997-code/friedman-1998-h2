"""Translate the original coordinates to Lean data, without proving anything."""
from pathlib import Path
import lzma,json
here=Path(__file__).resolve().parent
src=here.parent/'Friedman1998'
A,B,C=json.load(lzma.open(src/'blocks.json.xz'))
examples=json.loads((src/'examples.json').read_text())
def enc(ts):return '"'+ ' '.join(str(x) for t in ts for x in t) +'"'
def write(name,txt):
 (here/name).write_text(txt,encoding='utf8')
header="""import Checker
set_option autoImplicit false
namespace Friedman
"""
text=header+'def smallData : Array String := #[\n' + ',\n'.join(enc(A[str(n)]) for n in range(22,500)) + ']\n'
text+="""
def smallTiles (i : Nat) := decode (smallData[i]?.getD "")

theorem first478 : ∀ n : Nat, 22 ≤ n → n < 500 → Square n := by
  have checked : (List.range 478).all (fun i => sqTest (22+i) (smallTiles i)) = true := by
    native_decide
  intro n lo hi
  have h := List.all_eq_true.mp checked (n-22) (List.mem_range.mpr (by omega))
  rw [show 22+(n-22) = n by omega] at h
  exact sqTest_ok h
"""
for n in ['5506199','2000000000']:
 text+='def ex'+n+' := decode '+enc(examples[n])+'\n'
 text+='theorem square'+n+' : Square '+n+' := sqTest_ok (L := ex'+n+') (by native_decide)\n'
write('Examples.lean',text+'end Friedman\n')
print(len(A),len(examples['5506199']),len(examples['2000000000']))


# Supply exactly the original reserve pairs and all nonzero residues for each width.
def flat(ts): return enc(ts)[1:-1]
def string_list(rows): return '"'+ '|'.join(rows)+'"'
import sys
sys.path.insert(0,str(src))
import examples as eg
gaps=sorted(int(n) for n in eg.fix)
recipes=[eg.assemble(n,n,eg.fix[str(n)]) for n in gaps]
assert len(gaps)==12
print(gaps)
write('ExtraData.lean',header+
    'def gapList : List Nat := '+str(gaps)+'\n'+
    'def gapCoordinates := '+string_list([flat(r) for r in recipes])+'\n'+
    'def widths : List Nat := '+str(list(map(int,B)))+'\n'+
    'def rowCoordinates := '+string_list([f"{v} {r} {h} "+flat(ts) for v in B for r,(h,ts) in B[v].items()])+'\n'+
    'def reserveCoordinates := '+string_list([f"{u} {v} "+flat(ts) for u,v,ts in C])+'\n'+
    'end Friedman\n')
print(len(recipes),sum(len(r) for r in recipes),max(len(r) for r in recipes))

