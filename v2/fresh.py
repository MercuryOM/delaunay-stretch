from pathlib import Path
import os,re,subprocess,sys,time,concurrent.futures,ctypes,hashlib
if Path('clean24').is_dir():os.chdir('clean24')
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
walk('Upper24',set())
print('Project modules',len(names),'reachable',len(descend),'unreachable',sorted(names.keys()-descend.keys())[:6],flush=True)
lean=sys.argv[1]
dirs=[str(src)]+[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(';') if '/.lake/packages/' in p.replace(chr(92),'/')]
os.environ['LEAN_PATH']=';'.join(dirs)
if len(dirs)<2:raise RuntimeError('Missing Mathlib packages on LEAN_PATH')
running={}; done=set();failed=set();todo=set(descend)
logs=Path('logs')
logs.mkdir(exist_ok=True)
def mem():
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
 if mark.exists() and mark.read_text()==d and p.with_suffix('.olean').is_file():return 0,0
 t=time.monotonic()
 with log.open('wb') as f:
  rc=subprocess.run([lean,'-j1','-s65536','-DautoImplicit=false','-DmaxRecDepth=16384','-o',str(p.with_suffix('.olean')),str(p)],stdout=f,stderr=subprocess.STDOUT).returncode
 if not rc:
  msg=log.read_text(encoding='utf-8-sig',errors='replace')
  if 'sorryAx' in msg or 'declaration uses ' + chr(96)+'sorry' in msg:rc=100
 if not rc:mark.write_text(d)
 return rc,int(time.monotonic()-t)
if '--focus' in sys.argv:
 focus=set(sys.argv[sys.argv.index('--focus')+1:])
 todo=focus.union(*(descend[m] for m in focus))
if '--resume-part' in sys.argv:
 todo={n for n in todo if n!='Lean18J' and 'Lean18J' not in descend[n]}
if '--ready' in sys.argv:
 print('unverified',sorted(n for n in todo if not (logs/(n+'.ok')).is_file())[:13])
 raise SystemExit
pr={n:sum(n in a for a in descend.values()) for n in descend}
last=time.monotonic()-3
jobs=int(os.environ.get('DT_CLEAN_JOBS','1'))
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
   if cached or ((mem()>(25 if n in ['InitPos23','InitNeg23'] else float(os.environ.get('DT_CLEAN_MIN','18')))) and time.monotonic()-last>1.5):
    todo.remove(n);running[pool.submit(build,n)]=n
    if not cached:last=time.monotonic()
    continue
  time.sleep(.12)
print('done',len(done),'failed',sorted(failed),'blocked',len(todo),flush=True)
sys.exit(1 if failed or todo else 0)

