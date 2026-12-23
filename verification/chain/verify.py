"""Compile the supplement on a trusted v4 source build and replay the extension."""
from __future__ import annotations
import time, argparse, csv, hashlib, os, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
base = Path(__file__).resolve().parent

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--v4', required=True, type=Path, help='Directory with v4 review.py')
    ap.add_argument('--work', type=Path, help='Existing output of v4 review.py build')
    ap.add_argument('--packages', type=Path, help='Matching external .lake/packages, if used')
    ap.add_argument('--lean', help='Lean 4.38.0-rc1 executable')
    ap.add_argument('--out', type=Path, default=base/'run', help='New directory for this test')
    a = ap.parse_args()
    v4 = a.v4.resolve()
    work = a.work.resolve() if a.work else v4/'work'
    out = a.out.resolve()
    for name, sha in [
        ('review.py','5199000258537e9bf867ca02ed5d48a46dd40face3767f71c73e21407c0c285d'),
        ('Article.lean','190a7f0be004ee3285ec58eb208ef85e69a09c1870af7abeed4d63cce640236d'),
        ('DelaunayGraph.lean','ffabaed4a410ba1723d152f9198fcfefd8ccdc9be6a53ac45aa0435a7dace520')]:
        require(digest(v4/name)==sha, 'Different v4 source: '+name)
    sys.path.insert(0,str(v4))
    import review
    lean,env = review.environment(work,a)
    with (v4/'records/base-build.tsv').open(encoding='utf-8-sig') as f:
        records = list(csv.DictReader(f,delimiter='\t'))
    src = work/'v3/src'
    require(len({r['module'] for r in records})==649, 'Wrong module list')
    for row in records:
        n = row['module']
        require((src/'logs'/(n+'.ok')).read_text().strip()==row['transitive_source_digest'],
                'Different source closure: '+n)
        require((src/(n.replace('.','/')+'.olean')).is_file(),'Missing object: '+n)
    for n in ('Article','DelaunayGraph'):
        require((work/'paper'/(n+'.olean')).is_file(),'Missing interface: '+n)
    require(digest(base/'Nonattainment.lean')=='47d773201f199a6a2520d6e2a7dc7f2da8dce4380f49cf903232b7040c9cc3d0','Wrong price extension')
    print('v4 archive, 649 source records and two interface sources matched.',flush=True)
    require(not out.exists(),'Choose a fresh --out directory')
    out.mkdir(parents=True)
    shutil.copyfile(v4/'lean-toolchain',out/'lean-toolchain')
    env['LEAN_PATH'] = os.pathsep.join([str(out),str(work/'paper'),str(src),env['LEAN_PATH']])
    for mod in ['Nonattainment','DiskChain','ChainAudit']:
        shutil.copyfile(base/(mod+'.lean'),out/(mod+'.lean'))
        print(mod+'.lean SHA-256',digest(out/(mod+'.lean')),flush=True)
        cmd=[lean,'-j2','-s65536','-DmaxRecDepth=800','-DautoImplicit=false',
             '-o',mod+'.olean',mod+'.lean']
        print('>',*cmd,flush=True)
        start=time.monotonic()
        p=subprocess.run(cmd,env=env,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(mod+'.log')).write_bytes(p.stdout)
        output=p.stdout.decode('utf8').replace('\r\n','\n')
        print(output,'Exit',p.returncode,'seconds',round(time.monotonic()-start,2),flush=True)
        require(p.returncode==0 and 'sorryAx' not in output and 'warning:' not in output,mod)
        if mod=='Nonattainment':
            for n in ['local_certificate','measured_price_le','crossed_discount','strict_route',
                      'strict_ratio','not_attained','supremum_not_attained']:
                require("'DT.Nonattainment."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                        in output, 'Axiom list mismatch: '+n)
        elif mod=='DiskChain':
            for n in ['gate_geometry','span_eq','of_strict','minimum','upper','above','best','sharpness']:
                require("'DT.DiskChain."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                        in output,'Axiom list mismatch: '+n)
        else:
            require('Disk-chain replay and dependency checks passed.' in output,'Replay failed')
    print('All checks passed.',flush=True)

if __name__=='__main__':
    main()
