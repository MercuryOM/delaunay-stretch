"""Validated coordinate chart for the limiting chain. Needs python-flint 0.9.0."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'limit'))
from cert import *
from flint import acb as Z
from math import floor
if not __debug__:raise RuntimeError('Enable assertions')
def rot(t):return Z(t.cos(),t.sin())
def span(u,v):return hull(A(u),A(v))
def dot(x,y):return x.real*y.real+x.imag*y.imag
def det(x,y):return x.real*y.imag-x.imag*y.real
def norm(x):return dot(x,x)
def mag(x):
    s=norm(x)
    assert s>0
    return s.sqrt()
lo=A('1.59349860184618149760')
hi=A('1.59349860184618149764')
def narrow():
    for j,u in enumerate([lo,hi]):
        table=Table(u)
        signboxes(table)
        m,y,z=M(table,GG,BB)[:3]
        if j==0:assert m<0
        else:assert m>(y*y+z*z)/A('.001')
        print('narrow sign',m)
def root(table):
    signboxes(table)
    local(table)
    g=GG;b=BB
    _,p,q=M(table,g,b)[:3]
    r=A('.00002')
    # The Hessian averaged over the segment to the stationary point
    for i in range(12):
        v=g+rad(r);w=b+rad(r)
        a,c,d=hess(table,v,w)
        det=a*d-c*c
        assert det>0
        dg=(c*q-d*p)/det;db=(c*p-a*q)/det
        g=g+dg;b=b+db
        g0,b0=g.mid(),b.mid()
        r=g.rad().max(b.rad())*2
        if r<A('2e-14'):break
        assert abs(g0-GG)+r<A('.00002') and abs(b0-BB)+r<A('.00002')
        g=g0;b=b0
        _,p,q=M(table,g,b)[:3]
    print('g,b',g,b)
    assert r<A('2e-14')
    return g,b
J=14
def coeff(g,p,U,logr):
    x=S(p);t=S([g,1]);c=(1-x*x).sqrt()
    R0=(1+R(x,t,U))/x
    rr=(logr-R0.integral()).exp()
    v=rr*R0/c
    return [-R0,v*t.cos(),v*t.sin(),rr*(1/c-1),rr*(1/c+1)]
class Guide:
    def __init__(self,fixed=False):
        if fixed:
            tab=self.tab=Table(A('1.5934986018461815'))
            signboxes(tab)
            self.G=GG;self.D=BB
        else:
            tab=self.tab=Table(hull(lo,hi))
            self.G,self.D=root(tab)
        self.Al=ang(self.D);self.H=-self.G-self.D+self.Al
        self.step=step=X/tab.n
        D0=hull(0,step)
        x=tab.init;r=X/x;o=((L-X).cos()-r*(1-x*x).sqrt())*rot(-X)
        base=[r.log(),o.real,o.imag,A(0),A(0)]
        self.data=[]
        for g,p in tab.data:
            if g>self.G+step:break
            whole=horner(p,D0);b=g+D0
            lbox=base[0]-D0*(1+R(whole,b,tab.U))/whole
            c0=coeff(g,p,tab.U,base[0])
            c1=coeff(b,jet(whole,b,tab.U),tab.U,lbox)
            cs=[[v]+[q[i]/(i+1) for i in range(J)]+[w[J]/(J+1)] for v,q,w in zip(base,c0,c1)]
            self.data.append([p]+cs)
            base=[horner(z,step) for z in cs]
        e=self.eval(self.G)
        print('final x,log r,center x,y,lengths',*e)
        self.T=Z(e[2],e[3])+e[1].exp()*rot(self.G+e[0].asin())
        self.B=Z(e[2],e[3])+e[1].exp()*rot(self.G-e[0].asin())
        self.r=e[1].exp()*e[0]/self.D.sin()
        self.o=self.T-self.r*rot(self.G+self.D)
        self.W=self.o+self.r*rot(-self.H-self.Al)
        self.c,self.d=e[-2:]
        a=self.eval(self.H)
        b0=Z(a[2],a[3])+a[1].exp()*rot(self.H-a[0].asin())
        self.k=self.r*self.Al.sin()/(a[1].exp()*a[0])
        self.a=self.T-self.k*b0.conjugate()
        self.E=(self.a+self.k*self.a.conjugate())/(1-self.k*self.k)
        self.P=self.at(self.T,1);self.m=mag(self.P-self.W)
        self.xhit=2*X+self.c
        self.big=self.d+2*self.r*(self.D-self.Al)
        self.end=self.xhit+self.k*(self.big-a[-1]+self.k*(self.c-a[-2]))/(1-self.k*self.k)
        # both formulas have the same limit by equality of the finite rail lengths.
        print('scale, width, E, length',self.k,self.m,self.E,self.end)
    def eval(self,g):
        t=(g+X)/self.step
        s=int(float(t.lower()))-1;e=int(float(t.upper()))+1
        assert g>-X-A('1e-6') and g<self.G+A('.0002')
        if s<0:s=0
        e=min(e,len(self.data)-1)
        assert (s==0 or t>s) and t<e+1
        res=None;I=hull(0,self.step)
        for i in range(s,e+1):
            dt=(g+X)-i*self.step
            if dt<0 or dt>self.step:continue
            vals=[horner(z,dt.intersection(I)) for z in self.data[i]]
            res=vals if res is None else [hull(a,b) for a,b in zip(vals,res)]
        assert res is not None
        return res
    def turn(self,z,j):return z.conjugate() if j%2 else z
    def at(self,z,j):return self.E+self.k**j*self.turn(z-self.E,j)
    def val(self,h,j):return self.end+self.k**j*(h-self.end)
if __name__=='__main__':
    narrow();Q=Guide()

