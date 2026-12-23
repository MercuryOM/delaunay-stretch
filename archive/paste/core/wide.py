"""Additional angle range. Must be run with the core certificate."""
from cert import *
class Wide:
    def __init__(self,T):
        self.T=T;self.U=T.U
        self.k=T.value(X)[0];self.d=T.value(X)[1]
        self.start=self.U*X.sin()-1
        assert self.k-1-self.U*X.sin()>A('.004') and self.k+self.U*(1-X.sin())<3
    def value(self,g):
        # Clamped extension with one-sided derivative bounds.
        if g<-X:return (self.start,A(0),A(0))
        if g>X:return (self.k+self.U*(g.sin()-X.sin()),self.U*g.cos(),A(0))
        k,d,e=self.T.value(g.max(-X).min(X))
        if not g>-X:
            k=hull(k,self.start);d=hull(d,0)
        if not g<X:
            k=hull(k,self.k+self.U*(g.sin()-X.sin()));d=hull(d,self.U*g.cos())
        return k,d,A(0)

def wide(T):
    W=Wide(T)
    beta=(1/T.U).acos()
    assert A('.8923')<beta<A('.8925')
    assert (L-1)<A('.44')+A('.44').sin()
    clipped_wide(W,beta)
    stack=[(-beta,beta,A('.02'),L,0)]
    n=0
    while stack:
        j,l,r,s,d=stack.pop()
        g=hull(j,l);b=hull(r,s)
        a=ang(b);h=-g-b+a
        if h<-beta or h>beta:continue
        if g>-X and h>-X and g<X and h<X:continue
        _,u,v,*_=M(W,g,b,a)
        m=M(W,g.mid(),b.mid())[0]
        if m>abs(u)*g.rad()+abs(v)*b.rad():
            n+=1;continue
        assert d<50,(g,b,h)
        if l-j>s-r:
            m=(j+l)/2;stack.extend([(j,m,r,s,d+1),(m,l,r,s,d+1)])
        else:
            m=(r+s)/2;stack.extend([(j,l,r,m,d+1),(j,l,m,s,d+1)])
    print('additional contact boxes',n,flush=True)
def clipped_wide(W,beta):
    stack=[(-beta,beta,A('.02'),L,0)]
    n=0
    while stack:
        j,l,r,s,d=stack.pop()
        g=hull(j,l);b=hull(r,s);w=b.sin()
        x=beta-g-w
        if x<0 or x>A('.44'):continue
        a=x.max(A(0)).min(A('.44')).asin()
        if a+a.sin()>b-w:continue
        if x>A('-.1') and x<A('.6'):
            def value(g,b):
                x=beta-g-b.sin()
                c=(1-x*x).sqrt()
                f=F(W.U,g,b,W.value(g))
                slope=(1-W.U*x*beta.cos())/c-W.start
                return f[0]+x.asin()+W.U*c*beta.cos()-x*W.start,f[2]-slope,f[1]-b.cos()*slope
            v,p,q=value(g,b)
            if v>0 or value(g.mid(),b.mid())[0]>abs(p)*g.rad()+abs(q)*b.rad():
                n+=1;continue
        assert d<50,(g,b)
        if l-j>s-r:
            m=(j+l)/2;stack.extend([(j,m,r,s,d+1),(m,l,r,s,d+1)])
        else:
            m=(r+s)/2;stack.extend([(j,l,r,m,d+1),(j,l,m,s,d+1)])
    print('wide clipping boxes',n,flush=True)
if __name__=='__main__':
    t=Table(hull(UL,UH));signboxes(t);wide(t)

