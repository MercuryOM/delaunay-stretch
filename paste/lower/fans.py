"""Full exterior certificate. Seed data are used only after bounding the parameters."""
from chart import *
from skeleton import *
import json
from functools import lru_cache
from collections import defaultdict
events,raw=json.loads(Path(__file__).with_name('cuts.json').read_text())
def normkey(s):
    return s if len(s)==1 or s[1]==':' else s[0]+'0'+s[2:]
def side(key):return 1 if key in ('c','t0','b1','a1') else -1
def slope_at(s):
    u=normkey(s)
    return A(str(raw[u]))
def cross_scale(s,j):
    if s[0] in 'DWRP':return s[0]+str(int(s[1])+j)+s[2:]
    assert j==0
    return s
iunit=Z(0,1)
class Mesh(Guide):
    def __init__(self,fixed=False):
        super().__init__(fixed)
        self.rays=dict(Z=(-iunit,A(0),-L,A('.18')),
           C=(rot(L-2*X),2*X,A('.21'),A('.04')),
           B=(self.B,self.d,A('-.938'),A('.04')),
           T=(self.T,self.xhit,A('.688'),A('.18')),
           U=(self.at(self.B,1),self.val(self.d,1),A('.938'),A('.02')*self.m/self.k),
           W0=(self.W,self.big,A('-.054'),self.m*A('.381308')),
           P0=(self.P,self.val(self.xhit,1),A('-.971'),self.m*A('.329266')),
           R0=(self.at(self.B,2),self.val(self.d,2),A('-.938'),A('.02')*self.m))
        self.edges=defaultdict(list)
        self.radials={}
        self.hull={}
        self.evc=0;self.count=0;self.trans={};self.copies=0
    @lru_cache(None)
    def guard(self,s):
        if s[0]=='D':
            j,a=int(s[1]),int(s[2])
            u,v=map(A,extra[a])
            q=self.W+self.m*Z(u,v)
            return self.at(q,j),self.val(self.big+self.m*slope_at(s),j)
        name,t=s.split(':');j=int(name[1]) if len(name)>1 else 0
        q,h,d,w=self.rays[normkey(name)]
        a=w*A(ratio)**(-int(t))
        return self.at(q+a*rot(d),j),self.val(h+a*slope_at(s),j)
    def ray(self,s):
        name,t=s.split(':');j=int(name[1]) if len(name)>1 else 0
        q,h,d,w=self.rays[normkey(name)]
        return self.turn(rot(d),j),w*self.k**j*A(ratio)**(-int(t))
    def arc(self,key,t):
        self.evc+=1
        if key=='c':
            p=rot(L-2*X*t)
            return p,p,2*X*t,A(-1)
        j=int(key[1]);tp=key[0]
        if tp=='a':
            n=rot(self.G-self.D+2*(self.D-self.Al)*t)
            return self.at(self.o+self.r*n,j),self.turn(n,j),self.val(self.d+2*self.r*(self.D-self.Al)*t,j),-1/(self.r*self.k**j)
        g0=self.H if j else -X
        g=g0+(self.G-g0)*t
        x,w,ox,oy,u,v=self.eval(g)
        r=w.exp();o=Z(ox,oy)
        sign=1 if tp=='t' else -1
        n=rot(g+sign*x.asin());c=(1-x*x).sqrt()
        h=2*X+u if sign==1 else v
        curv=sign*(c+sign*R(x,g,self.tab.U))/(r*(1-sign*c))
        return self.at(o+r*n,j),self.turn(n,j),self.val(h,j),curv/self.k**j
    def pair(self,u,v,opposite):
        a,h=self.guard(u);b,l=self.guard(v)
        assert abs(h-l)<mag(a-b),(u,v,h-l,mag(a-b))
        self.edges[tuple(sorted([u,v]))].append(opposite)
    def event(self,key,u,v,seed,limit):
        def compare(t):
            p,n,h,c=self.arc(key,t)
            def F(s):
                if s=='*':return A(0)
                vec=self.guard(s)[0]-p
                return dot(vec,n)/norm(vec)
            return F(u)-F(v)
        r=A('2e-14')
        t=A(str(seed))
        # Use the very same parameter at a copied transition, even when a
        # different enclosure would also contain a sign change.
        if key in ('a1','a2') and all(s[0] in 'WRDP' and s[1]!='0' for s in (u,v)):
            box=self.trans['a'+str(int(key[1])-1),cross_scale(u,-1),cross_scale(v,-1)]
            self.copies+=1
        else:
            while True:
                assert r<limit,(key,u,v,t,r,limit)
                if compare(t-r)>0 and compare(t+r)<0:break
                r*=2
            box=t+rad(r)
        self.trans[key,u,v]=box
        p,n,h,c=self.arc(key,box)
        for s in [u,v]:
            if s=='*':continue
            q,l=self.guard(s)
            assert abs(l-h)<mag(q-p),(key,s,u,v,abs(l-h),mag(q-p),r)
        if '*' in [u,v]:
            q=self.guard(v if u=='*' else u)[0]
            tau=-side(key)*iunit*n
            assert c<0
            assert (1 if u=='*' else -1)*dot(q-p,tau)>0
            self.hull[(key,'start' if u=='*' else 'end')]=tau
        else:
            a=self.guard(u)[0]-p;b=self.guard(v)[0]-p
            assert dot(n,a)>0 and dot(n,b)>0 and side(key)*det(a,b)<0,(key,u,v)
            self.pair(u,v,p)
        return box
    def fan(self,key,s,t0,t1,left=False,right=False,depth=0):
        assert depth<28,(key,s,t0,t1)
        self.count+=1
        t=hull(t0,t1)
        if t.rad()<A('.025'):
            p,n,h,c=self.arc(key,t)
            if s=='*':
                if c<0:return
            else:
                w=self.guard(s)[0]-p
                d=dot(n,w)
                if d>0 and 2*d>c*norm(w):return
                if c<0 and (left or right):
                    a=dot(-side(key)*iunit*n,w)
                    if (left and a>0) or (right and a<0):return
        m=(t0+t1).mid()/2
        self.fan(key,s,t0,m,left,False,depth+1)
        self.fan(key,s,m,t1,False,right,depth+1)
    def arc_row(self,key,S):
        seeds=events[key]
        assert len(seeds)==len(S)-1
        ends=[A(0)]
        for i,(u,v,s) in enumerate(zip(S,S[1:],seeds)):
            limit=A(str(min(s-(seeds[i-1] if i else 0),(seeds[i+1] if i+1<len(seeds) else 1)-s)))/4
            cut=self.event(key,u,v,s,limit)
            assert cut>ends[-1]
            ends.append(cut)
        assert ends[-1]<1
        ends.append(A(1))
        for i,s in enumerate(S):
            if s!='*' and (i==0 or i==len(S)-1):
                self.tail(key,s,ends[i+1] if not i else ends[i],i!=0)
                continue
            self.fan(key,s,ends[i],ends[i+1],i>0 and S[i-1]=='*',i+1<len(S) and S[i+1]=='*')
        print('arc',key,len(S),'guards or hull, fans ok')
    def tail(self,key,s,cut,reversed_):
        hdir=-1 if reversed_ else 1
        p,n,h,c=self.arc(key,A(int(reversed_)))
        tau=-side(key)*iunit*n*hdir
        v,w=self.ray(s)
        rho=A(ratio);sigma=slope_at(s)
        assert abs(sigma)<1
        hc=abs(self.arc(key,cut)[2]-h)
        assert A('1.05')*w<hc<A('1.11')*w,(key,s,hc/w)
        # Local curvature up to the first finite cut.
        J=hull(A(int(reversed_)),cut)
        K=abs(self.arc(key,J)[3]).upper()
        e=K*w
        co=dot(tau,v);si=dot(n,v)
        assert si>A('.7') and abs(co)<A('.65')
        assert e<A('.006'),(key,s,e)
        # Angular bracket for the inner bridge measured in units of larger radius.
        q=1/rho
        for z,sg in [(A('.913'),-1),(A('.928'),1)]:
            # |p|^2 - q and n.p in normalized coordinates
            r=z*z+rad(e*z*z*z)
            nv=si+rad(e*z)
            np=rad(e*z*z/2)
            pv=co*z+rad(e*z*z/2)
            val=nv*(r-q)+np*(1+q-2*pv)
            assert sg*val>0,(key,s,e,z,val)
        # At the inner cut, at the outer cut for every subsequent site
        # and along their fan intervals. The finite outer cut was checked in event.
        for z in [A('.913'),A('.928'),rho*A('.913'),rho*A('.928')]:
            assert mag(v-tau*z)>abs(sigma-hdir*z)+e*z*z/2,(key,s,z,sigma,co,e)
        assert slope_at(s)==A(0) if s=='Z:45' else True
        self.radials[s]=e
    def joins(self):
        for tri in triples():
            for j in range(3):self.pair(tri[j-1],tri[j],self.guard(tri[j-2])[0])
        for (s,t),points in self.edges.items():
            if s[0] in 'WRDP' and s[1]!='0':
                assert t[0] in 'WRDP' and t[1]!='0'
                assert len(points)==1 and self.copies>0,(s,t,len(points))
                assert tuple(sorted([cross_scale(s,-1),cross_scale(t,-1)])) in self.edges
                continue
            if s[0]=='Z' and t[0]=='Z':
                assert len(points)==1
                points.append(-points[0].conjugate())
            assert len(points)==2,(s,t,len(points))
            a=self.guard(s)[0];b=self.guard(t)[0]
            u,v=points
            f=lambda p:det(b-a,p-a)
            assert f(u)*f(v)<0,(s,t,u,v)
            ct=lambda p:dot(p-a,p-b)/abs(f(p))
            assert ct(u)+ct(v)>0,(s,t,ct(u),ct(v))
        H=self.hull
        assert det(H['b0','start'],H['a0','end'])>0
        assert det(H['a0','start'],-H['c','start'])>0
        assert H['b0','end'].imag>0 and H['b0','end'].real>0
        for a in [('b0','start'),('a0','end')]:
            assert H[a].imag>0 and H[a].real>0
        assert H['a0','start'].real>0 and H['a0','start'].imag>0
        assert H['c','start'].imag<0 and H['c','start'].real>0
        print('checked convex hull, finite guard edges and ray tails',len(self.edges),len(self.radials))
    def core(self):
        assert A('.036')<self.k<A('.038')
        assert self.r>0 and self.o.real>0
        assert self.tab.init>X and self.eval(self.G)[0]<self.D.sin()
        assert self.eval(self.H)[0]>self.Al.sin()
        assert A(0)<self.Al<self.D<L and -X<self.H<self.G<A('-.2838')
        assert self.G-self.D>-L and self.G+self.D<L
        # Separation of limiting corners
        z=rot(L-2*X)
        assert self.E.real>1 and self.T.real>0 and self.W.real>0 and self.B.real>0
        d0,d1,d2,d3,d4=[mag(p-self.E) for p in [-iunit,self.B,z,self.T,self.W]]
        assert d0>d1>d2>d3>self.k*d1>d4>self.k*d3
        # Every Z site lies on the axis and has label zero.
        for j in range(46):assert slope_at('Z:'+str(j))==0
        # Independent coarse enclosure from the lengths only.
        assert self.end/self.E.real>A('1.5934986018461')
        print('direct quotient',self.end/self.E.real)
    def test(self):
        self.core()
        for key,seq in cells(45).items():self.arc_row(key,seq)
        self.joins()
        print('copied transitions',self.copies)
        print('arc evaluations',self.evc,'intervals',self.count)
if __name__=='__main__':
    fixed='--fixed' in sys.argv
    if fixed:ctx.prec=240
    print('fixed parameters' if fixed else 'root enclosure',ctx.prec,'bits')
    if not fixed:narrow()
    mesh=Mesh(fixed)
    mesh.test()
    if fixed:assert mesh.end/mesh.E.real>A('1.59349860184618149761')
    print('PASS: numerical inequalities for the full lower-bound construction')

