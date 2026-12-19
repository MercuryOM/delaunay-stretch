"""Run with Python 3.10+, Lean 4.38.0-rc1 and a matching prebuilt Mathlib.
python verify.py path/to/project-with-mathlib [path/to/lean]
No downloads. Uses a fresh temporary working directory.
"""
import os,sys,shutil,tempfile,subprocess,pathlib,re
from pathlib import Path
if not __debug__:raise RuntimeError("Run without -O")
src=Path(__file__).resolve().parent/'Lean'
root=Path(sys.argv[1]).resolve()
lean=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else Path(shutil.which('lean')).resolve()
mods='Main Dual Power Bridge Compact Conclusion Limit Blend Crossing Shortcut Four Fans Tangent Axis Wall Arms Ladder Reductions Pieces Extremum GateGeometry Collapse Walk Padding RingGuard Copies Depth Pull Window Shell Adjacent Cell Partition Arc Geometry Tape Axial Alternative Restore CutTheorem Combined Ordinate Increasing Coincident Thin Measured Clean Strict Spoke Mirror'.split()
version=subprocess.check_output([lean,'--version'],text=True)
print(version.strip(),flush=True)
assert '4.38.0-rc1' in version
lib=root/'.lake/packages'
dirs=[p/'.lake/build/lib/lean' for p in lib.iterdir() if p.is_dir()]
if (root/'Mathlib').exists():dirs.append(root/'.lake/build/lib/lean')
assert any((p/'Mathlib').is_dir() for p in dirs)
with tempfile.TemporaryDirectory() as td:
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([td,*map(str,dirs)]))
    lines=theorems=0
    for m in mods:
        s=(src/(m+'.lean')).read_text(encoding='utf-8-sig')
        assert not re.search(r'\b(sorry|axiom|admit|unsafe|native_decide)\b',s),m
        lines+=len(s.splitlines())
        (Path(td)/(m+'.lean')).write_text(s,encoding='utf-8')
        r=subprocess.run([lean,'-DautoImplicit=false','-o',m+'.olean',m+'.lean'],cwd=td,env=env,capture_output=True,encoding='utf8')
        log=r.stdout+r.stderr
        print(m,r.returncode,log.strip(),flush=True)
        assert r.returncode==0 and 'sorryAx' not in log and 'warning:' not in log
        for a in re.findall(r'depends on axioms: \[([^\]]*)\]',log):
            assert set(a.split(', '))<={'propext','Classical.choice','Quot.sound'}
        theorems+=log.count('depends on axioms:')+log.count('does not depend on any axioms')
    assert len(mods)==len(set(mods))==len(list(src.glob("*.lean")))
    print('PASS',len(mods),'modules',lines,'lines',theorems,'axiom reports. Partial formalization only.')
