"""Asymmetric central disk. This additional certificate uses cert.py and wide.py."""
from wide import *
BETA=A('.891')
ZERO=L-X
LIN=A('.16')
TILT=A('.016')
class Back:
    def __init__(self,T):
        self.T=T;self.U=U=T.U
        self.W=Wide(T)
        self.n=2048
        self.d=step=(BETA-X)/self.n
        x=T.init
        self.data=[]
        for i in range(self.n):
            g=-X-i*step
            box=g-hull(0,step)
            ball=x+rad(A('.00012'))
            v=(1-ball*ball)*(1-U*(ball*box.cos()+box.sin()))/(3*(1-U*box.cos())+(1-ball)*( -2*(1+ball)+U*(3*box.cos()-(1+ball)*box.sin())))
            assert v.is_finite() and ball.contains_interior(x-hull(0,step)*v),(i,x,ball,v)
            p=jet(x,g,U)
            p[N]=jet(ball,box,U)[N]
            self.data.append((g,p))
            n=4 if i<1890 else 32 if i<2020 else 256
            for j in range(n):
                s=hull(step*j/n,step*(j+1)/n)
                whole=horner(p,-s);q=g-s
                assert 0<whole<1 and kx(whole,q,U)>0
                k,d,h=KDH(whole,q,U)
                assert k>1+U*q.sin()+A('.004') and k<2 and abs(R(whole,q,U))<1,(i,k,R(whole,q,U),whole)
                assert abs(h)<40 and 0<d<2,(i,q,k,d,h)
            c=1-x*x;u=1-U*(x*g.cos()+g.sin());v=1+2*x*x-U*(3*x*g.cos()+c*g.sin())
            rx=(-2*x*u-c*U*g.cos() - (4*x-U*(3*g.cos()-2*x*g.sin()))*c*u/v)/v
            x=(x.mid()-step*R(x.mid(),g,U))+(x-x.mid())*(1-step*rx)+step*step*horner(p[2:],-step)
        self.last=x
        print('backwards branch',x.str(18))
        assert self.value(-BETA)[0]<0
        assert BETA<(1/U).acos()
    def left(self,g):
        c=g.mid().max(-BETA).min(-X)
        i=min(self.n-1,max(0,int(float((-X-c)/self.d))))
        assert (i==0 or c<self.data[i-1][0]) and (i==self.n-1 or c>self.data[i+1][0]-self.d)
        out=[]
        for j in [i-1,i,i+1]:
            if not 0<=j<self.n:continue
            a,p=self.data[j]
            if not(c>a or c<a-self.d):out.append(horner(p,c-a))
        if not c<-X:out.append(self.T.init)
        if not c>-BETA:out.append(self.last)
        x=out[0]
        for z in out[1:]:x=hull(x,z)
        k,d,_=KDH(x,c,self.U)
        r=abs(g-c)
        v=hull(A(0),TILT)
        if g>A('-.81'):v=A(0)
        if g<A('-.81'):v=TILT
        H=A(0,40)
        if r<A('.0002') and c>A('-.8'):H=KDH(x+rad(r),g,self.U)[2]
        return (k+rad(2*r)+TILT*(-g-A('.81')).max(A(0)),d+rad(40*r)-v,H)
    def normal(self,g):
        if g<X:return self.T.value(g)
        return self.W.value(g)
    def unclipped(self,g):
        if g<-X:return self.left(g)
        if g>-X:return self.normal(g)
        z=self.left(g.min(-X))
        v=self.normal(g.max(-X))
        return tuple(hull(a,b) for a,b in zip(z,v))
    def value(self,g):
        if g>-BETA:return self.unclipped(g)
        if g<-BETA:
            return self.left(-BETA)[0],A(0),A(0)
        k,d,h=self.unclipped(g.max(-BETA))
        return k,hull(d,0),hull(h,0)
def check_back(W):
    T=W
    W.start=W.value(-BETA)[0]
    beta=BETA
    assert A('.89')<beta<A('.8925')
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
    print('backwards contact boxes',n,flush=True)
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
    print('backwards clipping boxes',n,flush=True)
def central_bound(B):
    U=B.U
    def other(a):
        y=2*L-a-a.sin()
        b=y/2
        for i in range(7):b-=(b+b.sin()-y)/(1+b.cos())
        assert 0<b<1
        return b+rad(abs(b+b.sin()-y))
    def two(a):
        b=hull(other(a.lower()),other(a.upper()))
        bp=-(1+a.cos())/(1+b.cos())
        bpp=(a.sin()+b.sin()*bp*bp)/(1+b.cos())
        v=LIN*(a-ZERO)
        w=a.sin()-BETA
        t=v.max(w)
        dt=LIN if v>w else a.cos() if v<w else hull(LIN,a.cos())
        g=(v-a.sin()).max(-BETA);h=-t-b.sin()
        gp=dt-a.cos();hp=-dt-b.cos()*bp
        s=F(U,g,a,B.value(g));z=F(U,h,b,B.value(h))
        f=2*L+s[0]+z[0]
        df=s[1]+gp*s[2]+bp*z[1]+hp*z[2]
        dd=A(0)
        if v>w and g>A('-.79') and h>A('-.79') and h<0 and g<0:
            dd=(s[3]+2*gp*s[4]+gp**2*s[5]+a.sin()*s[2]
               +bp**2*z[3]+2*bp*hp*z[4]+hp**2*z[5]+bpp*z[1]
               +(b.sin()*bp**2-b.cos()*bpp)*z[2])
        return f,df,dd,h
    stack=[(ZERO,L,0)]
    n=m=0
    while stack:
        i,j,d=stack.pop()
        a=hull(i,j)
        f,df,dd,h=two(a)
        if h>-BETA and (f<0 or two(a.mid())[0]+abs(df)*a.rad()<0):
            n+=1;continue
        if j<ZERO+A('.0003') and dd<0 and h>-BETA:
            # Also check the entire interval back to ZERO.
            if two(hull(ZERO,j))[2]<0:m+=1;continue
        assert d<36,(a,f,df,dd,h)
        k=(i+j)/2;stack.extend([(i,k,d+1),(k,j,d+1)])
    print('central disk direct/derivative and stationary boxes',n,m)
    print('opposite signs central estimate K(-.891)',B.value(-BETA)[0])
if __name__=='__main__':
    T=Table(hull(UL,UH));signboxes(T);B=Back(T);check_back(B);central_bound(B)
