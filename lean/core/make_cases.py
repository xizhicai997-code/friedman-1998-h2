"""Convert the untrusted candidates to independent Lean verification units."""
from pathlib import Path
from array import array
import sys
here=Path(__file__).resolve().parent
src=here.parent.parent/'work'/'lean'/'cases'
factors=array('I')
with (src/'factor.bin').open('rb') as fp:factors.fromfile(fp,8000000)
choices={}
with (src/'choices.txt').open('rb') as fp:
 for line in fp:
  n,row=line.rstrip().split(b' ',1)
  choices[int(n)]=row
print(len(choices),'explicit candidates')
ds=[str(i).encode() if i else b'' for i in range(3000)]
intervals=[500]+list(range(100000,8000001,100000))
for i,(start,stop) in enumerate(zip(intervals,intervals[1:])):
 name=f'Part{i:02}'
 buf=b'|'.join(ds[factors[k]] if factors[k] else choices.get(k,b'') for k in range(start,stop))
 header=f'''import Batch
namespace Friedman.Batch
private def witness{i} := "'''
 tail=f'''"
set_option maxRecDepth 8192 in
theorem part{i} : holds {start} {stop} := result (cert := witness{i}) (by native_decide)
end Friedman.Batch
'''
 (here/(name+'.lean')).write_bytes(header.encode()+buf+tail.encode())
print('generated',len(intervals)-1,'files')

