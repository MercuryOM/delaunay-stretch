"""Interval recheck of the central half-arc versus the first turn.
Input: the paper's parameter bounds and an untrusted JSON subdivision.
Only integer arithmetic enters comparisons. Python 3.10+.
"""
import json,sys
from math import isqrt,factorial
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
if sys.flags.optimize: raise RuntimeError("Checks require assertions")
sys.setrecursionlimit(5000)
S=10**32
def ceil(a,b): return -((-a)//b)
def raw(a,b):
    assert a<=b
    z=object.__new__(I)
    z.a,z.b=a,b
    return z
class I:
    __slots__=('a','b')
    def __init__(self,a,b=None):
        lo=Fraction(a)*S
        hi=Fraction(a if b==None else b)*S
        self.a=lo.__floor__(); self.b=hi.__ceil__()
        assert self.a<=self.b
    def __add__(x,y):
        if type(y)==int:return raw(x.a+y*S,x.b+y*S)
        return raw(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __neg__(x):return raw(-x.b,-x.a)
    def __sub__(x,y):return x+-y
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)==int:return raw(min(x.a*y,x.b*y),max(x.a*y,x.b*y))
        t=(x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b)
        return raw(min(t)//S,ceil(max(t),S))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y)==int and y>0:return raw(x.a//y,ceil(x.b,y))
        assert y.a>0 or y.b<0
        return x*raw(S*S//y.b,ceil(S*S,y.a))
    def __repr__(x):return '[%.11g, %.11g]'%(x.a/S,x.b/S)
    def sqrt(x):return raw(isqrt(x.a*S),isqrt(x.b*S)+1)
    def mid(x):return raw((x.a+x.b)//2,(x.a+x.b)//2)
    def inside(x,y):return y.a<x.a and x.b<y.b
def trig(x):
    m=x.mid()
    assert abs(m.a)<=2*S
    e=max(x.b-m.a,m.a-x.a)+ceil(2**41*S,factorial(41))
    # Taylor at zero for the midpoint; Lipschitz constant 1 covers the box.
    a,b,t=I(1),I(0),I(1)
    for j in range(1,41):
        t=t*m/j
        if j%2:b=b+t*(-1)**(j//2)
        else:a=a+t*(-1)**(j//2)
    return a+raw(-e,e),b+raw(-e,e)
U=I('1.59349860184618149760','1.59349860184618149764')
X=I('.73908513321516064165531208767','.73908513321516064165531208768')
assert (trig(raw(X.a,X.a))[0]-raw(X.a,X.a)).a>0 and (trig(raw(X.b,X.b))[0]-raw(X.b,X.b)).b<0
G=I('-.283907637045','-.283907612045')
B=I('.712253153385','.712253178385')
A=I('.0293582749','.0293582781')

# Evaluate with endpoint B's using monotonicity.
def alpha_check(a,b):return a+trig(a)[1]-b+trig(b)[1]
assert alpha_check(raw(A.a,A.a),raw(B.a,B.a)).b<0 and alpha_check(raw(A.b,A.b),raw(B.b,B.b)).a>0
H=-G-B+A
sx=trig(X)[1]
x0=I('.87683692369486','.87683692369488')
def initial(x):
    c=(1-x*x).sqrt()
    return 1-2*x*x+U*(x*x*x*X-c*c*sx)-(U*sx-1)*c*c*c
assert initial(raw(x0.a,x0.a)).b<0 and initial(raw(x0.b,x0.b)).a>0
xx=I('.875','.879')
assert (1+2*xx*xx-U*(3*xx*X-(1-xx*xx)*sx)).b<0
# Taylor coefficients with convolution, division and the positive square root.
# States are x,rho,mu,Re p,Im p,cos g,sin g as in Appendix C.1.
def jets(Y,degree):
    cols=[[z] for z in Y]
    x,r,m,p,q,c,s=cols
    a=[];b=[];w=[];D=[];f=[];dr=[];dm=[];h=[];k=[];j=[]
    for n in range(degree):
        def mul(a,b):return sum(a[i]*b[n-i] for i in range(n+1))
        def div(value,prev,den):
            return (value-sum(prev[i]*den[n-i] for i in range(n)))/den[0]
        one=I(int(n==0))
        a.append(mul(x,x)); b.append(one-a[n])
        w.append(b[0].sqrt() if n==0 else (b[n]-sum(w[i]*w[n-i] for i in range(1,n)))/(2*w[0]))
        D.append(one+2*a[n]-U*(3*mul(x,c)+mul(b,s)))
        assert D[0].b<0 and w[0].a>0 and x[0].a>0
        h.append(one-U*(mul(x,c)+s[n]))
        f.append(div(mul(b,h),f,D))
        dr.append(div(-r[n],dr,x))
        dm.append(div(-dr[n],dm,w))
        k.append(mul(dm,x)); j.append(mul(dm,b))
        vals=[f[n],dr[n],dm[n],mul(k,c)-mul(j,s),mul(k,s)+mul(j,c),-s[n],c[n]]
        for col,v in zip(cols,vals):col.append(v/(n+1))
    return cols
def eval_at(C,h):
    a=C[-1]
    for v in reversed(C[:-1]):a=v+h*a
    return a
def step(Y,h):
    assert 0 <= h.a <= h.b <= S//512
    # Validate a tube using the first-exit argument, then bound the Taylor remainder.
    box=[y+I('-.006','.006') for y in Y]

    J=jets(box,1)
    assert all((y+raw(0,h.b)*v[1]).inside(z) for y,v,z in zip(Y,J,box))
    main=jets(Y,9);rem=jets(box,10)
    return [eval_at(a+[b[-1]],h) for a,b in zip(main,rem)]
Y0=[x0,X,X,sx*X,-sx*sx,X,-sx]
dh=I(1)/1024
@lru_cache(None)
def grid(i):
    if i==0:return Y0
    return step(grid(i-1),dh)
def state(g):
    t=g+X
    i=t.a//dh.a
    assert i>=0
    return step(grid(i),t-i*dh)
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def scale(c,a):return (c*a[0],c*a[1])
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def track(g,sign):
    x,r,m,p,q,c,s=state(g)
    return (p-sign*r*s,q+sign*r*c),m+sign*r
T,lT=track(G,1);V,lV=track(G,-1)
R=state(G)[1]/trig(B)[1]
O=sub(T,scale(R,trig(G+B)))
def central(t):
    a=2*t*X
    c,s=trig(a)
    return (s,c),a
def turn(t):
    a=2*(B-A)*t
    return add(O,scale(R,trig(G-B+a))),lV+R*a
print('Terminal quantities (rounded displays):',T,lT,V,lV,R,O)


DEN=10**20
@lru_cache(None)
def point(a,t):
    assert type(a)==type(t)==int and 0<=t<=DEN
    if a==4 or a==6:
        assert t<=45
        if a==4:base,rad,ang=central(I(1))[0],I('.04'),I('.21')
        else:base,rad,ang=T,I('.18'),I('.688')
        return add(base,scale(rad*I(Fraction(50,59)**t),trig(ang)))
    u=I(t)/DEN
    if a==0:return central(u)[0]
    if a==1:return track(-X+(G+X)*u,1)[0]
    assert a==2 and t==0
    return (I(0),I(-1))
@lru_cache(None)
def site(kind,n):
    return (central if kind==0 else turn)(I(n)/DEN)
def sep(a,b):
    p,l=a;q,m=b
    d=sub(p,q)
    return dot(d,d)-(m-l)*(m-l)
def gaps(box):
    a,b,c,d=box
    return sep(site(0,a),site(1,d)),sep(site(0,b),site(1,c))
def det(box,z,w):
    a,b,c,d=box
    p=central(I(a,b)/DEN)[0]
    q=turn(I(c,d)/DEN)[0]
    def coefficient(w):
        return cross(sub(q,p),sub(w,p)),dot(sub(p,w),sub(q,w))
    u,v=coefficient(z);r,s=coefficient(w)
    return u,r,u*s-r*v
counts=[0,0,0,0]; first=[]
def check_pair(box,z,w,depth=0):
    u,r,t=det(box,z,w)
    if u.a>0 and r.b<0 and t.b<0:
        counts[2]+=1
        counts[3]=max(depth,counts[3])
        if counts[1]==1:first.append((u.a,r.b,t.b))
        return
    if depth==18: raise ArithmeticError((box,u,r,t))
    a,b,c,d=box
    if b-a>=d-c:
        m=(a+b)//2
        children=[(a,m,c,d),(m,b,c,d)]
    else:
        m=(c+d)//2
        children=[(a,b,c,m),(a,b,m,d)]
    for y in children:check_pair(y,z,w,depth+1)
def visit(box,node):
    a,b,c,d=box
    if node==['gap']:
        q,r=gaps(box)
        if counts[0]==0:
            assert q.a>I('1.758').a and r.a>I('2.428').a
            print('first distance rectangle',box,q,r)
        counts[0]+=1
        assert q.a>=0 and r.a>=0,(box,q,r)
    elif node[0]=='pair':
        _,i,n,j,m=node
        counts[1]+=1
        z,w=point(i,n),point(j,m)
        if counts[1]==1:print('first two-site rectangle',node,box)
        check_pair(box,z,w)
    else:
        axis,m,l,r=node
        assert type(m)==int
        if axis=='u':
            assert a<m<b
            visit((a,m,c,d),l);visit((m,b,c,d),r)
        else:
            assert axis=='v' and c<m<d
            visit((a,b,c,m),l);visit((a,b,m,d),r)
visit((0,DEN,0,DEN),json.loads(Path(__file__).with_suffix('.json').read_text()))
assert counts[:2]==[59,45]
print('OK: gap, pair, refined pair boxes, maximum additional depth:',counts)

bounds=min(x[0] for x in first),max(x[1] for x in first),max(x[2] for x in first)
print('First pair, boxes / lower F1 / upper F2 / upper determinant:',len(first),*[v/S for v in bounds])

assert len(first)==4 and bounds[0]>I('.049').a and bounds[1]<I('-1.97').a and bounds[2]<I('-.052').a
assert counts[2:]==[323,5]
# Optional check of the geometric input to the four-direction test.
def conj(z):return z[0],-z[1]
F,Lh=track(H,1);J,Lb=track(H,-1)
k=R*trig(A)[1]/state(H)[1]
delta=sub(T,J)
E=add(T,scale(I(1)/(1-k*k),add(scale(k,conj(delta)),scale(k*k,delta))))
def copy_vector(v):return scale(k,conj(v))
m=dot(sub(T,F),sub(T,F)).sqrt()*k
assert m.inside(I('.000758','.000759')) and k.inside(I('.036','.038'))
assert E[0].a>I('1.06').a and dot(E,E).a>(I('1.066')*I('1.066')).b
a=scale(I(1)/dot(sub(T,F),sub(T,F)).sqrt(),conj(sub(F,E)))
w0=add(a,scale(I('.381308'),trig(I('-.054'))))
d5=add(a,(I(6),I('.12')))
r0=add(scale(k*k/m,sub(V,E)),scale(I('.02'),trig(I('-.938'))))
d2=add(a,(I('2.591740'),I('0.751475')))
for z,data in zip([copy_vector(w0),copy_vector(d5),r0,d2],
      ['-.0226 .0907 .094','.1856 .0855 .205','-.4057 -1.3041 1.366','1.6018 -1.6767 2.32']):
    u,v,r=map(I,data.split())
    assert all((x-y).inside(I('-.0001','.0001')) for x,y in zip(z,(u,v)))
    assert dot(z,z).b<(r*r).a
    print('four-site coordinate and radius pass:',z)
print('scale and distance',k,m)


# Appendix C.4: average unit tangents on the lower track and on the turn.
# In the stated orientation p runs backwards along the lower track.
def interval_union(cols):
    return tuple(raw(min(x.a for x in c),max(x.b for x in c)) for c in zip(*cols))
directions=[]
for i in range(32):
    g=I('-.313')+(G+I('.313'))*I(i,i+1)/32
    x,_,_,_,_,c,s=state(g)
    w=(1-x*x).sqrt()
    directions.append((s*w-c*x,-c*w-s*x))
p=interval_union(directions)
d=trig(I('-.938'))
low=G-B
# The direction of the chord on the turn has angle pi/2 + low + offset/2.
q=interval_union([(-s,c) for c,s in [trig(low+I('.0375')*I(i,i+1)/32) for i in range(32)]])
print('seam det bounds:',cross(p,q),cross(p,d),cross(d,q),dot(p,p),dot(q,q))
print('seam lengths:',lV-track(I('-.313'),-1)[1],I('.075')*R)
q=scale(I('.9997','1'),q) # sin(t)/t >= 1-t^2/6 for t<=.0375
assert cross(p,q).a>0 and cross(p,q).b<I('.2').a
assert all(v.a>I('.9').a for v in (cross(p,d),cross(d,q),dot(p,p),dot(q,q)))
assert (lV-track(I('-.313'),-1)[1]).b<I('.04501').a and (I('.075')*R).b<I('.045').a
assert (I('.02')*m/(k*k)).a>I('.00991').a
assert (G-(G-H)/4).a>I('-.313').a and (2*(B-A)/32).b<I('.075').a
# Appendix C.3, pair (2,3). Bound both the unit tangent and its average.
directions=[]
for i in range(64):
    g=-X+(G+X)*I(i,i+1)/(32*64)
    # first interval touches the exact initial point
    if i==0:
        y=step(Y0,raw(0,(g+X).b))
    else:y=state(g)
    x,_,_,_,_,c,s=y
    w=(1-x*x).sqrt()
    directions.append((c*x-s*w,c*w+s*x))
q=b=interval_union(directions)
d=(I(0),I(-1))
lam=I('.756')
z=I('0','2.18')*lam
det=cross(b,d)
gap=(2*cross(q,d)*dot(q,b)+cross(b,q)*z)*det-(1+I('1.18')*lam*lam)*det*det
quad=dot(q,q)-1-2*lam*dot(q,d)+lam*lam
print('ray seam:',q,gap,quad)
assert gap.a>I('.19').a and quad.a>I('.19').a
print('PASS: comparison (0,8), four-site input bounds, local estimates in C.3 and C.4')

