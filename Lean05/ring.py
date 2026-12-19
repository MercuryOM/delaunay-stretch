from pathlib import Path
import sys
if not __debug__: raise RuntimeError()
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'paste'/'lower'))
from fans import Mesh,A,Z,rot,X,L,det,dot,mag
alt='--alternate' in sys.argv
if alt:
    from flint import ctx
    ctx.prec=236
M=Mesh()
print('alternate',alt)
assert M.k>A('.036') and M.k<A('.038') and M.m>0
for name,x,y,r in [('W1:0','-.0226','.0907','.094'),('D15','.1856','.0855','.205'),('R0:0','-.4057','-1.3041','1.366'),('D02','1.6018','-1.6767','2.32')]:
    z=(M.guard(name)[0]-M.E)/M.m
    assert abs(z.real-A(x))<A('.0001') and abs(z.imag-A(y))<A('.0001') and mag(z)<A(r)
    print('guard',name,z,mag(z))
# cover entire right arm by finite core and a repeated set
def box(z,core):
    z=(z-M.E)/M.m
    lo=max(abs(z.real).lower(),abs(z.imag).lower())
    if not lo>A('.5'):return False
    return core or abs(z.real)+abs(z.imag)<1500
def check(key,i=0,n=1):
    assert n<=32768,(key,i,n)
    if n<64 or not box(M.arc(key,A(i).union(A(i+1))/n)[0],key in ['c','b0','t0']):
        return check(key,2*i,2*n)+check(key,2*i+1,2*n)
    return 1
for key in ['c','b0','t0','a0','b1','t1']:
    print('arc',key,check(key))
for name,(p,h,d,w) in M.rays.items():
    for i in range(64):
        z=p+w*rot(d)*A(i).union(A(i+1))/64
        assert box(z,name not in ('W0','P0','R0')),(name,i,z)
for i in range(6):assert box(M.guard('D0'+str(i))[0],False)
print('PASS core distance > m/2, repeating templates m/2 < distance < 1500 m')

# Adjacent-to-adjacent gap: normalize by m*k^i and reflect if needed.
# p in [.45,8.02], q in [0,.0171]. A smaller tail is enclosed in a square.
import numpy as np
from functools import lru_cache
from collections import Counter
count=Counter()
def norm(z):return z.real*z.real+z.imag*z.imag
def shift(z,j):return M.k**j*(z.conjugate() if j%2 else z)
def raw(key,t):
    if key.startswith('D'):return M.guard(key)[0]
    if key in M.rays:
        a,_,d,w=M.rays[key]
        return a+w*rot(d)*t
    return M.arc(key,t)[0]
@lru_cache(None)
def rect(key,j,i,n):
    if key=='small':return Z(A(0,A('.00012')),A(0,A('.00012')))
    return shift((raw(key,A(i).union(A(i+1))/n)-M.E)/M.m,j)
def size(z):return max(float(z.real.rad()),float(z.imag.rad()))
parts=['a0','b1','t1','P0','R0','W0']+['D0'+str(i) for i in range(6)]
witness=[]
for name in parts:
    if name.startswith('D'):ts=[A(0)]
    elif name in M.rays:ts=[A('1.18')**(-i) for i in range(12)]
    else:ts=[A(i)/32 for i in range(33)]
    for t in ts:
        v=(raw(name,t)-M.E)/M.m
        witness.extend(shift(v,j) for j in range(4))
w=np.array(list(map(complex,witness)))
def split(part):
    key,j,i,n=part
    assert key!='small' and n<2**29 and not key.startswith('D'),part
    return [(key,j,2*i,2*n),(key,j,2*i+1,2*n)]
def prep(key,j,L,U,eps):
    if alt:eps*=.73
    todo=[(key,j,0,1)]
    while todo:
        u=todo.pop()
        if u[3]<64 and key in ('b0','t0','a0','t1','b1','c'):
            todo.extend(split(u));continue
        z=rect(*u)
        if abs(z.real)>U or abs(z.imag)>U or norm(z)>U*U or norm(z)<L*L:continue
        if size(z)>eps:todo.extend(split(u));continue
        yield u
near=A('.0171')
assert 1500*M.k**5<A('.00012') and A('.5')*M.k>near and A('.5')/M.k>A('8.02')
core=['c','b0','t0','T','U','B','C','Z']
P=[r for s in core for r in prep(s,0,A('.45'),A('8.02'),.12)]
print('non-repeating points within outer band',len(P))
P.extend(r for s in parts for j in range(3) for r in prep(s,j,A('.45'),A('8.02'),.12))
assert 1500*M.k**3<A('.45')
Q=[r for s in parts for j in range(2,5) for r in prep(s,j,A(0),near,.0015)]+[('small',0,0,1)]
print('initial boxes',len(P),len(Q))
def cert(p,q,a,b):
    # chord runs from q to p. Use coordinates translated to q.
    d=p-q;x=a-q;y=b-q
    X=det(d,x);Y=det(d,y)
    if not (X>0 and Y<0):return False
    if alt:return X*dot(y,y-d)-Y*dot(x,x-d)<0
    return X*norm(y)-Y*norm(x)+det(x,y)*norm(d)<0
spokes=[]
for j in (1,2,3):
    a=shift((M.T-M.E)/M.m,j)
    nsp=19 if alt else 16
    for t in (A(i)/nsp for i in range(1,nsp)):
        b=shift((raw('a0',t)-M.E)/M.m,j)
        spokes.append((a,b))
def crossbar(p,q):
    for a,b in spokes:
        if det(b-a,p-a)*det(b-a,q-a)<0 and det(q-p,a-p)*det(q-p,b-p)<0:return True
    return False
def run(A0,B0,h=0):
    count['visited']+=1
    p=rect(*A0);q=rect(*B0)
    if norm(p)<A('.45')**2 or norm(p)>A('8.02')**2 or norm(q)>near**2:
        count['outside']+=1;return
    u=complex(p);v=complex(q)
    d=u-v;x=w-v
    cross=(d.conjugate()*x).imag
    pr=(x.conjugate()*(x-d)).real
    rat=pr/np.where(cross==0,1.,cross)
    i=np.where(cross>0,rat,np.inf).argmin()
    j=np.where(cross<0,rat,-np.inf).argmax()
    if cert(p,q,witness[i],witness[j]):
        count['accepted']+=1;return
    if crossbar(p,q):count["cross"]+=1;return
    for margin in [.15,.06,.015,.005]:
        cut=margin*abs(d)*abs(x)+4*abs(d)*size(q)
        I=np.where(cross>cut,rat,np.inf).argmin()
        J=np.where(cross<-cut,rat,-np.inf).argmax()
        if cert(p,q,witness[I],witness[J]):
            count['alternate']+=1;return
    count['splits']+=1
    if h>=30 or rat[i]>=rat[j] and A0[3]>=2048 and B0[3]>=2048:
        raise ArithmeticError((A0,B0,p,q,rat[i],rat[j]))
    if (size(p)*.02>size(q) and not A0[0].startswith('D')) or B0[0]=='small' or B0[0].startswith('D'):
        for a in split(A0):run(a,B0,h+1)
    else:
        for b in split(B0):run(A0,b,h+1)
for a in P:
    for b in Q:run(a,b)
assert count['visited']==len(P)*len(Q)+2*count['splits']
assert count['visited']==sum(count[k] for k in ('accepted','alternate','cross','outside','splits'))
print('PASS',count)

