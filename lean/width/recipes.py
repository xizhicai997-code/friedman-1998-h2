"""Supply strip factor lists, explicit spare indices and candidate height bounds."""
import os,sys,math,itertools
from pathlib import Path
root=Path(__file__).resolve().parent
os.chdir(root)
sys.path.insert(0,str(root.parents[1]/'certificates'))
import common as c
H=[c.H.get(i,0) for i in range(93)]
ids={(u,v):i for i,(u,v,ts) in enumerate(c.spares)}
Path('Meta.lean').write_text(f"""import Catalog
import Instances
namespace Data
def heights : Catalog.Heights := #{H}
def reserves : Catalog.Spares :=
  (Friedman.spares.map (fun e => (e.1.1,e.1.2,e.2.map Friedman.Tile.s))).toArray
end Data
""",encoding='utf8',newline='\n')
selected = set(map(int, sys.argv[1:])) if len(sys.argv) > 1 else None
for i,(lo,hi,cs) in enumerate(c.BANDS):
 if selected is not None and i not in selected: continue
 name=f'B{i:02}'
 def fmt(cs):
  k=max(0,hi//math.prod(cs)-2)
  ps=[ids[p] for p in itertools.combinations(cs,2) if p in ids][:k]
  assert len(ps)==k
  return ' '.join(map(str,cs))+'/'+ ' '.join(map(str,ps))
 text='|'.join(map(fmt,cs))
 Path(f'V{name}.lean').write_text(f"""import Meta
import G{name}
namespace {name}
def recipes := "{text}"
theorem certified : Catalog.audit Data.heights Data.reserves {lo} {hi} gs recipes = true := by native_decide
end {name}
""",encoding='utf8',newline='\n')
 base=int((root.parents[1]/'certificates'/f'return/{name}/prefix.txt').read_text().splitlines()[0].split()[5])
 Path(f'P{name}.lean').write_text(f"""import CatalogProof
import V{name}
import C{name}
namespace {name}
theorem band : Fast.BandOK {lo} {hi} :=
  Fast.replaySound (base := {base}) (Catalog.auditSound certified) checked
end {name}
""",encoding='utf8',newline='\n')

