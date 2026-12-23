"""Generate interval Bernstein data from exact dyadic Chebyshev weights."""
import numpy as np
from flint import arb as R,arb_poly as Poly,arb_mat,ctx
from math import comb,factorial
from pathlib import Path
import struct,sys,json
ctx.prec=220
L=R.pi()/2
def times(z,k,p):
    t=np.moveaxis(z,k,-1);d=t.shape[-1];new=d+len(p)-1
    x=t.reshape(-1,d)
    u=np.empty((len(x),new),object)
    for j,r in enumerate(x):
        a=Poly(list(r))*p
        u[j]=[a[i]for i in range(new)]
    return np.moveaxis(u.reshape(t.shape[:-1]+(new,)),-1,k)
def mat(z,k,T):
    t=np.moveaxis(z,k,-1);d=t.shape[-1]
    r=t.reshape(-1,d)
    B=arb_mat(len(r),d,list(r.flat))*T
    return np.moveaxis(np.array(B.tolist(),object).reshape(t.shape[:-1]+(B.ncols(),)),-1,k)
def pad_add(z,b):
    dims=np.maximum(z.shape,b.shape)
    v=np.full(dims,R(0),object)
    v[tuple(map(slice,z.shape))]=z
    v[tuple(map(slice,b.shape))]+=b
    return v
def deriv(z,j,s):
    u=np.moveaxis(z,j,0)
    return np.moveaxis(np.stack([r*(k*s)for k,r in enumerate(u)if k]),0,j)
def seq(n,p):
    a=[Poly([1]),p]
    while len(a)<n:a.append(2*p*a[-1]-a[-2])
    return arb_mat(n,n,[r[i]for r in a for i in range(n)])
def getcoeff(c,s):
    for i,p in enumerate([Poly([1,-1]),Poly([s,-s]),Poly([1,-2])]):c=mat(c,i,seq(c.shape[i],p))
    return c
def bern(z):
    for k in range(3):
        n=z.shape[k]
        z=mat(z,k,arb_mat(n,n,[R(comb(j,i))/comb(n-1,i) for i in range(n)for j in range(n)]))
    return z
def export(out,z,name):
    b=bern(z)
    raw=[int((x*2**42).lower().floor().unique_fmpz()) for x in b.flat]
    print(name,b.shape,min(raw),max(raw),flush=True)
    assert max(map(abs,raw))<2**60
    out.write(struct.pack('<3i',*b.shape))
    out.write(np.asarray(raw,'<i8').tobytes())
def build(out,c,U,sgn):
    p=getcoeff(c,sgn)
    da=deriv(p,0,1/L);dg=deriv(p,1,-sgn/L);dy=deriv(p,2,R('-.5'))
    export(out,-da,'pencil')
    v=Poly([0,1]);y=1-2*v;r=2*v;w=r*(1+y)
    x=Poly([0 if i%2==0 else (-1)**(i//2)*L**i/factorial(i) for i in range(32)]+[R(0,1)*L**32/factorial(32)])
    d=Poly([0 if i%2 else (-1)**(i//2)*L**i/factorial(i)for i in range(32)]+[R(0,1)*L**32/factorial(32)])
    C=x; S=sgn*d;h=1-d
    # V=2yP-(1-y^2)P_y, N=P+(1+y)P_y
    V=pad_add(times(p,2,2*y),-times(dy,2,w))
    N=pad_add(p,times(dy,2,1+y))
    one=np.array([[[R(1)]]],object)
    H=pad_add(one*U,times(pad_add(one,-V),1,S))
    def term(F,a,g,q):return times(times(times(F,2,q),1,g),0,a)
    J=term(H,x*d,Poly([1]),r)
    for F,a,g,q in [(H,x*h,Poly([1]),Poly([1])),(one,-x*x,C,Poly([1])),(N,d,C,r*r),(V,d*h,C,Poly([1])),(da,x,C,w),(dg,-x*d,C,w)]:
        J=pad_add(J,term(F,a,g,q))
    for k in [0,2]:
        i,j,m=J.shape
        b=np.full((i+m-3,j,J.shape[k]),R(0),object)
        for s in range(i):
            for t in range(m):
                if s+t<2:
                    assert all(v.is_zero() for v in J[s,:,t]);continue
                b[s+t-2,:,s if k==0 else t]=J[s,:,t]
        export(out,b,'slide')
def generate(folder,outfile):
    j=json.loads((folder/'profile.json').read_text())
    z=np.array(j['coef'],object)
    assert z.ndim==3 and all(v==0 for (i,k,l),v in np.ndenumerate(z) if (i+l)%2==0)
    c=np.vectorize(lambda v:R(v)/2**j['shift'],otypes=[object])(z)
    with open(outfile,'wb') as out:
        for sign in [1,-1]:build(out,c,R(j['target']),sign)
if __name__=='__main__':generate(Path(__file__).parent,sys.argv[1])

