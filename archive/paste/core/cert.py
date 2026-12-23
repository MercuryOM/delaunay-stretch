from arbproof import *
def signboxes(table):
    st=X/table.n;U=table.U
    for g,p in table.data:
        for j in range(8):
            s=hull(st*j/8,st*(j+1)/8)
            l=g+s;x=horner(p,s)
            K,D,H=KDH(x,l,U)
            assert K>1+U*l.sin()+A('.004') and K<3 and 0<D<2 and abs(H)<8,(g,j,K)
            assert abs(R(x,l,U))<A("1.6")
            # for the equality path, t=g+x must increase strictly with g
            if not l>A(0):assert -1<R(x,l,U)<0,(l,x,R(x,l,U))
            if not l>A('-.2838'):
                assert x>A('.55') and D/U+ A('.03')<l.cos(),(l,D/U,l.cos())
    print('profile and all same-sign comparisons passed',flush=True)
def clipped(table):
    U=table.U
    stack=[(-X,X,A('.02'),L,0)]
    k=table.value(-X)[0]
    n=0
    while stack:
        j,l,r,s,d=stack.pop()
        g=hull(j,l);b=hull(r,s)
        w=b.sin();x=X-g-w
        if x<0 or x>A('.44'):continue
        x=x.max(A(0)).min(A('.44'))
        a=x.asin()
        if a+x>b-w:continue
        v=a-b+U*((1-x*x).sqrt()*X-b.cos()*g.cos())+w*table.value(g)[0]-x*k
        if v>0:n+=1;continue
        assert d<49,(g,b,v)
        if l-j>s-r:
            m=(j+l)/2;stack.extend([(j,m,r,s,d+1),(m,l,r,s,d+1)])
        else:
            m=(r+s)/2;stack.extend([(j,l,r,m,d+1),(j,l,m,s,d+1)])
    print('left endpoint clipping',n,flush=True)
def ang(b):
    return hull(fixed_a(b.lower()),fixed_a(b.upper()))
def abform(T,g,b):
    # compare just the second derivative bounds for Taylor
    a=ang(b)
    return M(T,g,b,a)
def hess(T,g,b):
    # elementary uniform enclosure of Hessian
    return abform(T,g,b)[3:]
def good(h,mu):
    a,c,d=h
    return a>mu and (a-mu)*(d-mu)>c*c
def mt(T,c,e,r,s):
    m,d,f,*_=M(T,c,e)
    if not m>0:return False
    v=m-abs(d)*r-abs(f)*s
    if not v>0:return False
    a,h,w=hess(T,c+rad(r),e+rad(s))
    if a>0 and a*w>h*h:return True
    return v>(abs(a.min(A(0)))*r*r+2*abs(h)*r*s+abs(w.min(A(0)))*s*s)/2
def grid(T):
    stack=[(-X,X,A('.02'),L,0)]
    counts=[0]*4;depth=0
    while stack:
        j,l,r,s,d=stack.pop()
        depth=max(depth,d)
        g=hull(j,l);b=hull(r,s);a=ang(b)
        h=-g-b+a
        if h>X or h<-X:counts[0]+=1;continue
        if abs(g-GG)<A('.00002') and abs(b-BB)<A('.00002'):
            counts[1]+=1;continue
        if d>=4 and mt(T,g.mid(),b.mid(),g.rad(),b.rad()):
            counts[2]+=1;continue
        assert d<55,(g,b,h,d)
        if l-j>s-r:
            m=(j+l)/2;stack.extend([(j,m,r,s,d+1),(m,l,r,s,d+1)])
        else:
            m=(r+s)/2;stack.extend([(j,l,r,m,d+1),(j,l,m,s,d+1)])
        counts[3]+=1
        if counts[3]%40000==0:print('grid',counts,depth,flush=True)
    print('switch comparison',counts,'depth',depth,flush=True)
def local(T):
    g=GG+rad(A('.00002'));b=BB+rad(A('.00002'))
    a=ang(b);h=-g-b+a
    assert -X<h<0 and 0<b<L and -X<g<0
    assert 0<a.sin()<b.sin()
    z=T.segment(g);v=T.segment(h)
    assert -X<h<g<0 and z>A('.55') and b.sin()>z and a.sin()<v and X<T.init
    assert a.sin()/v<A('.06')
    assert 0<g+b.sin()<A('.38')
    q=b.cos()*g.sin()+b.sin()*T.value(g)[1]/T.U
    assert abs(q-(g+b.sin()).sin())<A('.01')
    print('gate transversality: x>.55, vertical margin>.03, truncation perturbation<.01; contraction<.06')
    assert A('.02')**2 < A('.004')*A('.99')
    assert UL*X>1 and UL*X.sin()>1 and UL*A(1).sin()>1
    print('Hessian',hess(T,g,b),flush=True)
    assert good(hess(T,g,b),A('.0005'))
    p,q,r=M(T,GG,BB)[:3]
    assert p-abs(q)*A('.00003')-abs(r)*A('.00003')+A('.00025')*A('.00002')**2>0
    print('local center',p,q,r,flush=True)
if __name__=='__main__':
    T=Table(hull(UL,UH))
    signboxes(T);local(T)
    clipped(T);grid(T)
    l=Table(UL);signboxes(l);assert M(l,GG,BB)[0]<0
    t=Table(UH);signboxes(t)
    z,j,k=M(t,GG,BB)[:3]
    assert z>(j*j+k*k)/A('.001')
    print('sign change passed; restricted sharp constant strictly between 1.59349860184618145 and 1.59349860184618155')

