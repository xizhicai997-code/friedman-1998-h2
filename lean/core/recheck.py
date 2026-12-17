"""Recheck the submitted .lean files using Lean 4.24.0; no external verifier is invoked."""
from pathlib import Path
import os,sys,subprocess,shutil
here=Path(__file__).resolve().parent
os.chdir(here)
local=here.parent.parent/'work'/'lean'
bin_dir=local/'lean-4.24.0-windows'/'bin'
lib=local/'mathlib4-4.24.0'
if (bin_dir/'lean.exe').exists():
    os.environ['PATH']=str(bin_dir)+os.pathsep+os.environ['PATH']
paths=[str(here)]
if (lib/'.lake/build/lib/lean/Mathlib/NumberTheory/Bertrand.olean').exists():
    paths.extend(str(x/'.lake/build/lib/lean') for x in [lib,*(lib/'.lake/packages').iterdir()])
if os.environ.get('LEAN_PATH'):paths.append(os.environ['LEAN_PATH'])
os.environ['LEAN_PATH']=os.pathsep.join(paths)
v=subprocess.check_output(['lean','--version'],text=True)
print(v,flush=True)
if 'version 4.24.0,' not in v:sys.exit('Require Lean 4.24.0')
def compile_unit(name,log=None):
    print('Checking',name,flush=True)
    p=subprocess.run(['lean','-j2','-s65536','-o',name+'.olean',name+'.lean'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout.decode('utf-8','replace'),end='',flush=True)
    if log: (here/log).write_bytes(p.stdout)
    p.check_returncode()
if '--result-only' in sys.argv:
    compile_unit('Result','result.log')
    sys.exit()
for name in 'Geometry Checker Grid Split Balance Labels Tail Reduction Strips Rows Examples ExtraData Blocks Small Batch ArithmeticBands WidthGoal Instances Family Audit'.split():
    compile_unit(name,{'Audit':'audit.log','Rows':'rows.log','WidthGoal':'widthGoal.log','Family':'family.log'}.get(name))
if '--core' in sys.argv:sys.exit()
compile_unit('Main','main.log')
subprocess.run([sys.executable,'check_parts.py'],check=True)
compile_unit('CheckedSmall','checkedSmall.log')
compile_unit('Result','result.log')
