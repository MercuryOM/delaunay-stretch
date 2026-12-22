"""Local v4 replay. Python 3.10+ and the pinned Lean toolchain. No package installs."""
import hashlib,os,sys,subprocess,shutil,zipfile,tempfile,urllib.request,time,threading
from pathlib import Path
BASE=Path(__file__).resolve().parent
PIN='leanprover/lean4:v4.38.0-rc1'
REV='4b0b4e960f459d46bcc702df65fcda065cba602f'
SOURCE='d96b9ac111537b11a271d82b1d6447759633ffa1338ee78ac95c513a848e81fc'
KERNEL='757eb991e0bcb804b50089f3de1c7f76a83cec10cdcdb1df19fa5246ab03913e'
STREAM='4dcdc928be78ddfc04c64c252ff4f31522bfa47ffc155a6d8d82bf7e796d5d72'
URL='https://github.com/MercuryOM/delaunay-stretch/releases/download/v4/Delaunay-Kernel.zip'
def require(test,why):
    if not test: raise ValueError(why)
def checked(f,h):
    m=hashlib.sha256()
    with f.open('rb') as r:
        for b in iter(lambda:r.read(1048576),b''):m.update(b)
    require(m.hexdigest()==h,'SHA-256 mismatch: '+f.name+'. Obtain a clean copy. No replay accepted.')
    print('SHA-256 OK',f.name,h,flush=True)
def fetch(dest):
    print('Downloading v4 kernel ZIP from GitHub (214 MB). To work offline, put it next to replay.py.',flush=True)
    with tempfile.TemporaryDirectory(dir=BASE) as temp:
        f=Path(temp)/dest.name
        with urllib.request.urlopen(URL,timeout=120) as r,f.open('xb') as w:
            require(r.url.startswith('https://'),'Unexpected redirect')
            for b in iter(lambda:r.read(1048576),b''):
                w.write(b)
                require(w.tell()<=213540159,'Unexpected file size')
                if w.tell()%16777216==0:print(w.tell()//1048576,'MiB',flush=True)
        checked(f,KERNEL)
        with f.open('rb') as src,dest.open('xb') as out:shutil.copyfileobj(src,out)
def check():
    require(sys.version_info>=(3,10),'Use Python 3.10 or newer.')
    require(sys.flags.optimize==0,'Run without -O.')
    print('Delaunay Proof Atlas / v4 / DT.Paper.main',flush=True)
    path=os.environ.get('PATH','')+os.pathsep+str(Path.home()/'.elan'/'bin')
    env=dict(os.environ,PATH=path,ELAN_TOOLCHAIN=PIN,PYTHONUTF8='1')
    lean=shutil.which('lean',path=path)
    require(lean,'Lean missing. Install Elan and run: elan toolchain install '+PIN)
    version=subprocess.check_output([lean,'--version'],text=True,env=env).strip()
    print(version,flush=True)
    require('4.38.0-rc1' in version and REV in version,'Wrong Lean version or revision. Use '+PIN)
    prefix=Path(subprocess.check_output([lean,'--print-prefix'],text=True,env=env).strip())
    checker=shutil.which('leanchecker-paranoid',path=str(prefix/'bin'))
    require(checker,'Missing leanchecker-paranoid in the pinned Lean bin directory.')
    print('1/4  Checking the verification package.',flush=True)
    source=BASE/'Delaunay-Verification.zip'
    checked(source,SOURCE)
    kernel=BASE/'Delaunay-Kernel.zip'
    require(shutil.disk_usage(BASE).free>1800000000,'At least 1.8 GB free disk space required.')
    if not kernel.exists():fetch(kernel)
    checked(kernel,KERNEL)
    with tempfile.TemporaryDirectory(prefix='atlas-',dir=BASE) as tmp:
        wd=Path(tmp)
        with zipfile.ZipFile(source) as z:z.extractall(wd)
        def run(args):
            subprocess.run([sys.executable,'-E','-B','-X','utf8','review.py',*args],cwd=wd,env=env,check=True)
        print('2/4  Auditing sources, table extracts and declaration index.',flush=True)
        run(['audit'])
        print('3/4  Checking the 1.30 GB stream and declaration inventory.',flush=True)
        run(['inspect','--proof',str(kernel)])
        proof=wd/'work'/'supplied'/'DelaunayGraph.jsonl'
        checked(proof,STREAM)
        print('4/4  Replaying with leanchecker-paranoid. The recorded run took about 49 minutes.',flush=True)
        now=time.monotonic()
        with subprocess.Popen([checker,'--from-export',str(proof)],cwd=wd,env=env) as proc:
            try:
                while True:
                    try:rc=proc.wait(timeout=60);break
                    except subprocess.TimeoutExpired:print('Kernel running:',int(time.monotonic()-now),'seconds elapsed',flush=True)
            except BaseException:
                if proc.poll() is None:proc.terminate()
                raise
        print('Kernel exit code',rc,'after',round(time.monotonic()-now,1),'seconds',flush=True)
        require(rc==0,'Kernel rejected the export or stopped early.')
    print('PASS: Lean kernel accepted the v4 export rooted at DT.Paper.main.',flush=True)
    print('This replay does not rebuild sources or check the separate v4.1 supplement.')
if __name__=='__main__':
    try:check()
    except (Exception,KeyboardInterrupt) as e:
        print('STOPPED. No successful replay reported.',str(e),file=sys.stderr)
        sys.exit(1)

