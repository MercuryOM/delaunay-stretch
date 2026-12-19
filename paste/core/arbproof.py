"""Rigorous validated integration and comparisons for the restricted control theorem.
Python >=3.11, python-flint 0.9.0. All decimals in strings are exact targets enclosed by Arb.
"""
from flint import arb as A,arb_series as S,ctx
if not __debug__:raise RuntimeError()
ctx.prec=180
N=19;ctx.cap=N+2
L=A.pi()/2
def hull(a,b):return A(a).union(A(b))
def rad(v):return A(0,1)*v
def central():
    a=A('.73908513321516064165531208767387340401341175890075')
    B=a+rad(A('1e-48'))
    assert B.lower().cos()>B.lower() and B.upper().cos()<B.upper()
    return B
X=central()
UL=A('1.59349860184618145')
UH=A('1.59349860184618155')
GG=A('-.283907624545');BB=A('.712253165885')
def R(x,g,U):
    a=1-x*x
    return a*(1-U*(x*g.cos()+g.sin()))/(1+2*x*x-U*(3*x*g.cos()+a*g.sin()))
def KDH(x,g,U):
    c=(1-x*x).sqrt()
    v=c*c*c
    return ((1-2*x*x+U*(x*x*x*g.cos()+c*c*g.sin()))/v,
        (U*(g.cos()+x*c*c*g.sin())-x)/v,((2-x*x)*U*x*g.cos()-1)/v)
def kx(x,g,U):
    v=1-x*x
    return -x*(1+2*x*x-U*(3*x*g.cos()+v*g.sin()))/(v*v*v.sqrt())
def initial(U):
    x=A('.87683692369487')
    B=x+rad(A('1e-10'))
    der=kx(B,-X,U)
    assert der>0
    C=x-(KDH(x,-X,U)[0]-U*X.sin()+1)/der
    assert B.contains_interior(C)
    return C
def jet(x,g,U):
    g=S([g,1]);cs=g.cos();sn=g.sin()
    coeff=[x]
    for i in range(N):
        X=S(coeff);q=X*X
        p=(1-q)*(1-U*(X*cs+sn))/(1+2*q-U*(3*X*cs+(1-q)*sn))
        coeff.append(p[i]/(i+1))
    return coeff
def horner(coeff,t):
    v=coeff[-1]
    for c in reversed(coeff[:-1]):v=c+t*v
    return v
class Table:
    def __init__(self,U):
        self.U=U; self.n=512
        step=X/self.n
        x=initial(U);self.init=x;self.data=[]
        for i in range(2*self.n):
            g=-X+i*step
            box=g+hull(0,step)
            for d in ['.002','.003','.004']:
                ball=x+rad(A(d))
                v=R(ball,box,U)
                if v.is_finite() and ball.contains_interior(x+hull(0,step)*v):break
            else:raise ValueError('tube',i)
            p=jet(x,g,U)
            p[N]=jet(ball,box,U)[N]
            whole=horner(p,hull(0,step))
            assert 0<whole<1 and kx(whole,box,U)>0
            # J0=K-1-U*sin(g) must be positive. Test below on smaller subintervals.
            self.data.append((g,p))
            c=1-x*x;u=1-U*(x*g.cos()+g.sin());v=1+2*x*x-U*(3*x*g.cos()+c*g.sin())
            rx=(-2*x*u-c*U*g.cos() - (4*x-U*(3*g.cos()-2*x*g.sin()))*c*u/v)/v
            x=(x.mid()+step*R(x.mid(),g,U))+(x-x.mid())*(1+step*rx)+step*step*horner(p[2:],step)
            assert x.rad()<A('1e-6'),(i,x)
        self.last=x
        print('input U, y and x(X)',U.str(24),self.init.str(24),x.str(22),flush=True)
    def end(self,g):
        # Input may slightly exceed the integration interval. Clip using only proven tube endpoints.
        i=min(2*self.n-1,max(0,int(float((g+X)/X*self.n))))
        lo,hi=self.data[i][0],self.data[i][0]+X/self.n
        if g<lo and i>0:i-=1
        elif g>hi and i<2*self.n-1:i+=1
        assert (i==0 or g>self.data[i-1][0]) and (i==2*self.n-1 or g<self.data[i+1][0]+X/self.n)
        out=[]
        for j in [i-1,i,i+1]:
            if not 0<=j<2*self.n:continue
            l,p=self.data[j];r=l+X/self.n
            if not (g<l or g>r):out.append(horner(p,g-l))
        if g<=-X.upper() or not g>-X:out.append(self.init)
        if not g<X:out.append(self.last)
        assert out
        v=out[0]
        for z in out[1:]:v=hull(v,z)
        return v
    def segment(self,g):
        return self.end(g.mid())+rad(A('1.6')*g.rad())
    def value(self,g):
        c=g.mid().min(X).max(-X)
        x=self.end(c)
        k,d,f=KDH(x,c,self.U)
        r=abs(g-c)
        # K is extended linearly outside [-X,X]. Global derivative checks precede this call.
        Y=x+rad(r*A('1.6'))
        H=A(0,8)
        if r<A('.02'):
            H=KDH(Y,g,self.U)[2]
            if not(g>-X and g<X):H=hull(H,0)
        return k+rad(r*2),d+rad(r*8),H

def fixed_a(b):
    a=A(0)
    y=b-b.sin()
    for _ in range(8):a=a-(a+a.sin()-y)/(1+a.cos())
    assert A('-.01')<a<A('1')
    return a+rad(abs(a+a.sin()-y))
def F(U,g,b,tup):
    K,D,H=tup;c=b.cos();w=b.sin()
    return (-b-U*c*g.cos()+w*K, -1+U*w*g.cos()+c*K, U*c*g.sin()+w*D,
             U*c*g.cos()-w*K, -U*w*g.sin()+c*D,U*c*g.cos()+w*H)
def M(table,g,b,ab=None):
    U=table.U
    f=F(U,g,b,table.value(g))
    a=fixed_a(b) if ab is None else ab
    h=-g-b+a
    j=F(U,h,a,table.value(h))
    p=(1-b.cos())/(1+a.cos());q=p-1
    r=(b.sin()+a.sin()*p*p)/(1+a.cos())
    return (f[0]-j[0],f[2]+j[2],f[1]-p*j[1]-q*j[2],
      f[5]-j[5], f[4]+p*j[4]+q*j[5],
      f[3]-p*p*j[3]-2*p*q*j[4]-q*q*j[5]-r*(j[1]+j[2]))


