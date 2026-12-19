"""Independent symbolic checks of identities. Does not verify geometric hypotheses."""
import sympy as s
if not __debug__: raise RuntimeError("Enable assertions")
U,c,x,C,S,y,P,Pa,Pg,Py=s.symbols("U c x C S y P Pa Pg Py")
Y=s.symbols("Y")
def check(f):
    p=s.Poly(s.cancel(f).as_numer_denom()[0],c,C)
    assert s.expand(s.rem(s.rem(p.as_expr(),c**2+x**2-1,c),C**2+S**2-1,C))==0
Y0=(Y-c*S)/(x*C)
def diff(q):return s.diff(q,x)*c-s.diff(q,c)*x-s.diff(q,S)*c*C+s.diff(q,C)*c*S
T=x*S*(1-c*y)+c*C*(c-y)
check((x*C*diff(Y0)).subs(Y,c*S+x*C*y)-T)
w=1-y**2
K=y*(1+U*S)+w*P
F=-U*c*C+x*K
J=C*(-1+diff(F)+F.diff(P)*(Pa-c*Pg))+T*(K.diff(y)+w*Py)
V=2*y*P-w*Py
N=P+(1+y)*Py
H=U+S-S*V
Q=x*(c*(1-y)+1-c)*H+C*(-x*x+c*(1-y)**2*N+c*(1-c)*V+x*w*(Pa-c*Pg))
check(J-Q)
print("ok: fixed phase, height and cleared derivative")
G,B,D,E,a,b,v,H1,H2=s.symbols("g b d h a w v P1 P2")
q=s.symbols("q")
def k(g,t,h):return t*(1+U*s.sin(g))+(1-t*t)*h
f=-B-U*s.cos(B)*s.cos(G)+s.sin(B)*k(G,y,H1)
h=-a-U*s.cos(a)*s.cos(E)+s.sin(a)*k(E,v,H2)
ff=-B+s.sin(B)-U*s.cos(G+B)+s.sin(B)*(1-y)*((1+y)*H1-1-U*s.sin(G))
hh=-a-s.sin(a)-U*s.cos(E-a)+s.sin(a)*(1+v)*((1-v)*H2+1+U*s.sin(E))
assert s.expand(s.expand_trig(f-ff))==0 and s.expand(s.expand_trig(h-hh))==0
print("ok: shared endpoint decompositions")
