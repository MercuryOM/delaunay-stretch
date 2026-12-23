from pathlib import Path
from zipfile import ZipFile
from hashlib import sha256
import json,sys
if not __debug__: raise RuntimeError('enable assertions')
zpath=Path("Upper24-review.zip")
if zpath.exists() and '--terms-only' not in sys.argv:
    with ZipFile(zpath) as z:
        checks=z.read("SHA256SUMS").decode().splitlines()
        assert len(checks)+1 == len(set(z.namelist())) == len(z.namelist())
        for line in checks:
            h,n=line.split("  ",1)
            assert sha256(z.read(n)).hexdigest()==h,n
            if n in ('Upper24.jsonl','roots24.txt'):assert sha256(Path(n).read_bytes()).hexdigest()==h,n
        print('Verified hashes for',len(checks),'archive entries.')
want=set(Path('roots24.txt').read_text(encoding='utf-8-sig').split())
names={0:''}
roots=set()
axs=set()
with open("Upper24.jsonl","rb") as f:
    for line in f:
        if line.startswith(b'{"in":'):
            a=json.loads(line)
            k=a.get('str',a.get('num',{}))
            if k:names[a['in']]=(names.get(k['pre'],'?')+'.'+str(k.get('str',k.get('num')))).strip('.')
        elif line.startswith(b'{"axiom":'):
            axs.add(names[json.loads(line)['axiom']['name']])
        elif line.startswith(b'{"thm":'):
            n=names[json.loads(line)['thm']['name']]
            if n in want:roots.add(n)
print('Axioms:',sorted(axs))
print('Verified',len(roots),'requested theorem names. Missing:',sorted(want-roots))
assert want==roots
assert axs <= {'propext','Classical.choice','Quot.sound'}


