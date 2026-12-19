"""Additional audit of periodic edge pairing, arithmetic hooks, and tilt identities.
Run from any directory after the two principal certificates."""
from pathlib import Path
import sys
from collections import defaultdict
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'lower'))
from fans import Mesh, cells, triples, cross_scale, det, side, A, X, L, lo, hi, UL, UH
from fractions import Fraction
import json
if not __debug__:raise RuntimeError()
assert A('1.59349860184617')<UL<lo<hi<UH<A('1.59349860184619')
assert A(json.loads((base/'profile.json').read_text())['target'])<UL
assert (base/'core/arbproof.py').read_text(encoding='utf-8-sig').replace("assert A('-.01')<a<A('1')","assert A('-.01')<a<A('.5')").strip()==(base/'lower/limit/arbproof.py').read_text(encoding='utf-8-sig').strip()
assert (base/'core/cert.py').read_bytes()==(base/'lower/limit/cert.py').read_bytes()
assert UH*A('.55').sin()<1
print('same ODE and local root comparison, parameter enclosure passed')
m=Mesh()
def copies(N=7,K=55):
    rows=cells(K)
    edges=defaultdict(list)
    def record(a,b,name):
        if a=='*' or b=='*':return
        k=tuple(sorted((a,b)))
        edges[k].append((1 if a<b else -1,name))
    def curve(seq,sign,key):
        for u,v in zip(seq,seq[1:]):
            if sign==1:record(v,u,key)
            else:record(u,v,key)
    for key in ['c','b0','t0','a0','b1','a1']:
        curve(rows[key],side(key),key)
    for j in range(N+1):
        for key in ['t1','b2','a2']:
            curve([cross_scale(n,j) for n in rows[key]],side(key)*(-1)**j,(key,j))
    for tri in triples():
        ids=range(1) if any(t[0] not in 'WRPD' for t in tri) else range(N+1)
        a,b,c=[m.guard(t)[0] for t in tri]
        orient=det(b-a,c-a)
        assert abs(orient)>0
        for j in ids:
            seq=[cross_scale(t,j) for t in tri]
            if (orient>0)==bool(j%2):seq=seq[::-1]
            for u,v in zip(seq,seq[1:]+seq[:1]):record(u,v,('triple',tri,j))
    count=0; classes=set()
    for e,l in edges.items():
        if all(q[0]=='Z' for q in e):
            assert len(l)==1
            continue
        if all(q[0] in 'WRPD' for q in e):
            levels=[int(t[1]) for t in e];j=min(levels)
            assert max(levels)-j<=1
            if j>N:continue
            classes.add(tuple(sorted(cross_scale(t,-j) for t in e)))
        else:classes.add(e)
        assert len(l)==2 and sum(q for q,_ in l)==0,(e,l)
        count+=1
    print('oriented guard edge pairs',count,'classes apart from Z',len(classes),'depth',N,'ray index',K)
copies()
import sympy as sp
c,x,g,q,y,z,u,a,w=sp.symbols("c x g q y z u a w", real=True)
si=sp.sin;co=sp.cos
Z=c*si(g)+x*co(g)*y
lhs=-u*c*co(g)+x*(u*co(g)*y*si(q)+1-co(q))
rhs=-u*c*co(g-q)+u*Z*si(q)+(x-u*c*co(g))*(1-co(q))
assert sp.expand(sp.expand_trig(lhs-rhs))==0
v=x-u*c*co(g)
assert sp.expand(c*v.diff(x)-x*v.diff(c)-c*v.diff(g)-(c+u*x*co(g)-u*c*c*si(g)))==0
b,h,p,r,k,t=sp.symbols("b h p r k t", real=True)
y=1-r*co(h)*(1+p)/co(g)
R=1-co(q)+k+u*co(g)*y*si(q)
B=p*(1+u*si(h))+(1-p*p)*t
assert sp.expand(R-1-u*si(g)-r*(1+u*si(h)+B)-(k-co(q)+u*(co(g)*si(q)-si(g))-r*(1+p)*(1+u*(si(h)+co(h)*si(q))+(1-p)*t)))==0
print('tilt, derivative and mixed comparison identities passed')

