"""Analytic/interval wall test for the right arm. Uses the revised lower chart only."""
from pathlib import Path
import sys
if not __debug__:raise RuntimeError()
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'paste'/'lower'))
from fans import Mesh,A,Z,rot,X,L,extra,ratio,iunit,dot,mag
M=Mesh()
assert A(ratio)>1 and A(ratio)<2
assert M.k>0 and M.k<A('.038')
def clear(p):
    return p.real>0 and p.imag>A('-1.18') and p.imag<1 and p.real+p.imag+1>0 and mag(p)>1
# q+dz for |dz|<=r. Controls all subsequent reflected similarities at once.
def ball(q,r):
    return q.real>r and q.imag-r>A('-1.18') and q.imag+r<1 and q.real+q.imag+1>2*r and mag(q)>1+r
assert ball(M.E,A('.04'))
assert mag(M.E)<2
def small(q):
    assert abs(q.real-M.E.real)+abs(q.imag-M.E.imag)<5
    assert 5*M.k**2<A('.04')
def point(z):
    assert clear(z),z
    small(z)
counts={}
def track(key,i,n,d=0):
    assert d<28,(key,i,n)
    t=A(i).union(A(i+1))/n
    p,normal,h,c=M.arc(key,t)
    if clear(p) and abs(p.real-M.E.real)+abs(p.imag-M.E.imag)<5:
        counts[key]=counts.get(key,0)+1
        return
    # The first point is known exactly: -i or exp(i(L-2X)).
    if key in ('t0','b0') and i==0 and n>=512:
        tang=(-1 if key=='t0' else 1)*iunit*normal
        assert dot(p,tang)>0 and tang.real>0 
        if key=='b0':assert tang.real+tang.imag>0
        else:assert p.real+p.imag+1>0 and p.real>0
        assert p.imag>A('-1.18') and p.imag<1
        small(p)
        print('strict departure at',key,'[0,1/',n,']')
        return
    track(key,2*i,2*n,d+1)
    track(key,2*i+1,2*n,d+1)
for key in ('b0','t0','a0','b1','t1','a1'):
    for i in range(128):track(key,i,128)
print('track leaves',counts)
# j>=2: use the unscaled H..G subtracks of t0,b0 or the a0 arc.
for name,(q,h,theta,w) in M.rays.items():
    if name=='Z':continue
    assert w>0
    r=rot(theta)
    if name=='C':
        assert dot(q,r)>0
        assert q.real>w and q.imag+w<1 and q.imag-w>A('-1.18') and q.real+q.imag+1>2*w
    else:
        for j in range(64):point(q+w*r*A(j).union(A(j+1))/64)
    if name in ('W0','P0','R0'):
        for j in range(64):point(M.at(q+w*r*A(j).union(A(j+1))/64,1))
    print('ray',name,'passed')
for i in range(6):
    for j in range(2):point(M.guard('D'+str(j)+str(i))[0])
print('PASS right non-axial non-central sites including tails. Central arc by identity.')

