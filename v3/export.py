"""Regenerate a dependency-closed export after rebuild.py. Never overwrite a previous export."""
import argparse, os, pathlib, shutil, subprocess
from pathlib import Path
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--exporter', default='leanexport', help='Path to the leanexport executable')
p.add_argument('--out', type=Path, default=Path('Rebuilt.jsonl'))
a = p.parse_args()
root = Path(__file__).resolve().parent
src = root / 'src'
exporter = shutil.which(a.exporter)
if not exporter and a.exporter=='leanexport':
    prefix = subprocess.check_output(['lean','--print-prefix'],cwd=root,text=True).strip()
    exporter = shutil.which(a.exporter,path=str(Path(prefix)/'bin'))
if not exporter:
    raise RuntimeError('Provide --exporter PATH_TO_LEANEXPORT')
if len(list((src/'logs').glob('*.ok')))!=649 or not (src/'Exact26.olean').is_file():
    raise ValueError('Run rebuild.py first')
dirs = [str(Path(q).resolve()) for q in os.environ.get('LEAN_PATH','').split(os.pathsep)
        if '/.lake/packages/' in q.replace(chr(92),'/')]
if not dirs:
    dirs = [str(d.resolve()) for d in sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean')) if d.is_dir()]
if not dirs:
    raise RuntimeError('Mathlib packages missing')
os.environ['LEAN_PATH'] = os.pathsep.join([str(src)]+dirs)
roots = (root/'roots.txt').read_text(encoding='utf-8-sig').split()
with a.out.open('xb') as f:
    subprocess.run([exporter,'Exact26','--',*roots],stdout=f,cwd=src,check=True)
print('Exported',a.out.stat().st_size,'bytes from',len(roots),'roots')

