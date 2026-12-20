"""Windows is the tested build environment. Run on a fresh extraction for independent verification."""
from pathlib import Path
import os,re,subprocess,sys,time,concurrent.futures,ctypes,hashlib
import shutil,argparse
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description="Check the source manifest and build all 649 proof modules.")
parser.add_argument("--lean",default="lean",help="Lean 4.38.0-rc1 executable")
parser.add_argument("--jobs",type=int,default=1)
parser.add_argument("--resume",action="store_true",help="Reuse only this machine's matching, trusted checkpoints")
parser.add_argument("--plan",action="store_true",help="Check the hashes and dependency graph only")
a=parser.parse_args()
if a.jobs<1:parser.error("use at least one job")
files={}
for line in (root/'SOURCES.sha256').read_text(encoding='utf-8').splitlines():
 h,n=line.split("  ",1)
 if h!=hashlib.sha256((root/n).read_bytes()).hexdigest():raise ValueError("source changed: "+n)
 files[n]=h
if len(files)!=649 or set(files)!={p.relative_to(root).as_posix() for p in (root/'src').rglob("*.lean")}:
 raise ValueError("unexpected source set")
lean=shutil.which(a.lean)
dirs=[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if '/.lake/packages/' in p.replace(chr(92),'/')]
if not dirs:
 dirs=[str(d.resolve()) for d in sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')) if d.is_dir()]
os.chdir(root/'src')
src=Path.cwd()
names={'.'.join(p.with_suffix('').parts):p for p in Path('.').rglob('*.lean')}
deps={n:set(re.findall(r'^(?:public )?import\s+([a-zA-Z0-9._]+)',p.read_text(encoding='utf-8-sig'),re.M)) & names.keys() for n,p in names.items()}
def walk(n,seen):
 if n in seen:raise ValueError('cyclic '+str(seen))
 if n in descend:return descend[n]
 d=set()
 for m in deps[n]:d.update(walk(m,seen|{n}));d.add(m)
 descend[n]=d
 return d
descend={}
walk('Exact26',set())
print('Project modules',len(names),'reachable',len(descend),'unreachable',sorted(names.keys()-descend.keys())[:6],flush=True)
if len(descend)!=649:raise ValueError("not all sources are dependencies")
if a.plan:raise SystemExit
if not lean:raise RuntimeError("Lean executable missing")
if not dirs:raise RuntimeError("Run lake exe cache get in the extracted package first, or supply a matching LEAN_PATH")
ver=subprocess.check_output([lean,'--version'],text=True).strip()
print(ver,flush=True)
if '4.38.0-rc1' not in ver:raise RuntimeError('need Lean 4.38.0-rc1')
os.environ['LEAN_PATH']=os.pathsep.join([str(src)]+dirs)
if not a.resume and any(src.rglob("*.olean")):raise RuntimeError("Use a fresh extraction or explicitly request --resume")
running={}; done=set();failed=set();todo=set(descend)
logs=Path('logs')
logs.mkdir(exist_ok=True)
def mem():
 if os.name!="nt":return 1000.0
 class M(ctypes.Structure):_fields_=[('length',ctypes.c_uint32),('load',ctypes.c_uint32)]+[(n,ctypes.c_uint64) for n in ['t','f','totpf','availpf','t2','t3','t4']]
 v=M()
 v.length=ctypes.sizeof(v)
 ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(v))
 return v.availpf/1e9
def digest(n):
 h=hashlib.sha256()
 for m in sorted(descend[n]|{n}):h.update(names[m].read_bytes())
 return h.hexdigest()
def build(n):
 p=names[n];log=logs/(n+'.log')
 mark=logs/(n+'.ok')
 d=digest(n)
 if a.resume and mark.exists() and mark.read_text()==d and p.with_suffix('.olean').is_file():return 0,0
 t=time.monotonic()
 with log.open('wb') as f:
  rc=subprocess.run([lean,'-j1','-s65536','-DautoImplicit=false','-DmaxRecDepth=16384','-o',str(p.with_suffix('.olean')),str(p)],stdout=f,stderr=subprocess.STDOUT).returncode
 if not rc:
  msg=log.read_text(encoding='utf-8-sig',errors='replace')
  if 'sorryAx' in msg or 'declaration uses ' + chr(96)+'sorry' in msg:rc=100
 if not rc:mark.write_text(d)
 return rc,int(time.monotonic()-t)
pr={n:sum(n in a for a in descend.values()) for n in descend}
last=time.monotonic()-3
jobs=a.jobs
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
 while todo or running:
  for f in list(running):
   if f.done():
    n=running.pop(f)
    rc,elapsed=f.result()
    (failed if rc else done).add(n)
    if elapsed or rc:print(len(done),n,rc,elapsed,flush=True)
  ready=[n for n in todo if deps[n] <= done]
  if not ready and not running:break
  if ready and len(running)<jobs:
   n=max(ready,key=lambda n:(pr[n],n))
   cached=(logs/(n+'.ok')).exists()
   if cached or not running or ((mem()>(25 if n in ['InitPos23','InitNeg23'] else float(os.environ.get('DT_CLEAN_MIN','17')))) and time.monotonic()-last>1.5):
    todo.remove(n);running[pool.submit(build,n)]=n
    if not cached:last=time.monotonic()
    continue
  time.sleep(.12)
print('done',len(done),'failed',sorted(failed),'blocked',len(todo),flush=True)
sys.exit(1 if failed or todo else 0)

