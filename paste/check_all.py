"""Offline audit entry point. Use an unpacked copy with its original filenames."""
from pathlib import Path
from hashlib import sha256
import subprocess,sys
base=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Please enable Python assertions')
lines=(base/'SHA256SUMS').read_text(encoding='utf8').splitlines()
for line in lines:
    expected,rel=line.split('  ',1)
    f=(base/rel).resolve()
    assert f.is_relative_to(base) and f.is_file(),rel
    assert sha256(f.read_bytes()).hexdigest()==expected,rel
print('File hashes matched',len(lines),flush=True)
if '--manifest-only' in sys.argv:sys.exit(0)
for job in ['algebra.py','identities.py','audit.py','lower/fans.py','lower/fans.py --fixed','outer.py','seam.py','replay_alt.py','seam.py --alternate']:
    print('Running',job,flush=True)
    subprocess.run([sys.executable,'-B',*job.split()],cwd=base,check=True)
print('All local numerical and symbolic checks passed. Review the geometric proofs separately.')

