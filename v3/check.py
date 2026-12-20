"""Verify the exported names, axiom list, manifest and, by default, replay with a local Lean kernel."""
from pathlib import Path
import argparse, hashlib, json, os, shutil, subprocess
ROOT = Path(__file__).resolve().parent
DEFAULT_EXPORT = ROOT / 'Proof.jsonl'
REQUIRED = {'DT.Exact25.target', 'DT.Exact25.best', 'DT.Exact25.exact_ratio',
            'DT.Exact25.unique', 'DT.GP26.exact_value', 'DT.GP26.common_endpoints'}
AXIOMS = {'propext','Classical.choice','Quot.sound'}
def require(ok, message):
    if not ok:
        raise ValueError(message)
def digest(path):
    h = hashlib.sha256()
    with open(path,'rb') as f:
        for block in iter(lambda:f.read(1024*1024),b''):
            h.update(block)
    return h.hexdigest()
def hashes():
    manifest = ROOT/'SHA256SUMS'
    index = set()
    for entry in manifest.read_text(encoding='utf-8-sig').splitlines():
        expect, name = entry.split('  ', 1)
        path = (ROOT/name).resolve()
        require(ROOT in path.parents and name not in index,'Invalid manifest entry '+name)
        require(digest(path) == expect, 'Hash mismatch or missing file '+name)
        index.add(name)
    require({'roots.txt','Proof.jsonl','src/Main.lean','src/Exact25.lean','src/Exact26.lean'} <= index,'Incomplete manifest')
    require(sum(f.endswith('.lean') and f.startswith('src/') for f in index)==649,'Unexpected source count')
    print('SHA-256 hashes match for',len(index),'archive entries.',flush=True)
def inspect(path):
    roots = set((ROOT/'roots.txt').read_text(encoding='utf-8-sig').split())
    require(REQUIRED <= roots and len(roots)==37,'Unexpected root list')
    names, found, axioms, branches = {0:''}, set(), set(), set()
    count = 0
    with open(path,'rb') as f:
        meta = json.loads(next(f))['meta']
        require(meta['lean']['version']=='4.38.0-rc1','Unexpected Lean version')
        for line in f:
            if line.startswith(b'{"in":'):
                a = json.loads(line)
                k = a.get('str',a.get('num'))
                if k:
                    names[a['in']] = (names[k['pre']]+'.'+str(k.get('str',k.get('num')))).strip('.')
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)['axiom']['name']])
            elif line.startswith(b'{"thm":'):
                count += 1
                n = names[json.loads(line)['thm']['name']]
                if n in roots:
                    found.add(n)
                if n.startswith('DT.Tiles25.'):
                    branches.add(n.rsplit('.',1)[-1])
    print('Export format',meta['format']['version'],'Lean',meta['lean']['version'],'theorem declarations',count)
    print('Axioms',sorted(axioms),'requested roots',len(found),'of',len(roots))
    require(roots==found,'Missing roots '+repr(sorted(roots-found)))
    require(axioms==AXIOMS,'Unexpected axiom set '+repr(axioms))
    table = (ROOT/'pairs.tsv').read_text(encoding='utf-8-sig').splitlines()[1:]
    need = {(i,j) for i in range(16) for j in range(i, 40 if i<8 else 48)}
    actual = set()
    for row in table:
        i,j,mod,term = row.split('\t')
        i,j = int(i),int(j)
        key = {(8,15):'nodeD',(11,16):'nodeL'}.get((i,j),'k%02da%02d_ok'%(i,j))
        require(key in term and (ROOT/'src'/(mod+'.lean')).is_file(),'Bad case index '+key)
        require(key in branches,'Missing case '+key)
        actual.add((i,j))
    require(len(table)==584 and actual==need,'Incomplete pair index')
    print('The export includes the 584 indexed cases. This inventory alone does not validate proofs.',flush=True)
def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--terms-only',action='store_true',help='Only inspect names and axioms, without checking proofs or hashes')
    p.add_argument('--file',type=Path,default=DEFAULT_EXPORT,help='An independent export, skipping the release checksums')
    p.add_argument('--checker',default='leanchecker-paranoid',help='Path to the local Lean checker')
    a=p.parse_args()
    if not a.terms_only and a.file.resolve()==DEFAULT_EXPORT:
        hashes()
    inspect(a.file)
    if a.terms_only:return
    checker=shutil.which(a.checker)
    if not checker and a.checker=='leanchecker-paranoid':
        prefix=subprocess.check_output(['lean','--print-prefix'],cwd=ROOT,text=True).strip()
        checker=shutil.which(a.checker,path=str(Path(prefix)/'bin'))
    require(checker is not None,'Provide --checker PATH_TO_LEANCHECKER_PARANOID')
    subprocess.run([checker,'--from-export',str(a.file.resolve())],check=True)
    print('Lean kernel replay completed successfully.')
if __name__=='__main__':
    run()

