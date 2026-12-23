"""Exact algebra checks, not a formal verification of the geometric argument."""
import sympy as S
if not __debug__: raise RuntimeError("Assertions required")
R=S.Rational
def check(name,z):
    assert S.expand(S.together(z).as_numer_denom()[0])==0,name
    print('ok',name)
def sc(t):return 2*t/(1+t*t),(1-t*t)/(1+t*t)
t,u,m,R0=S.symbols('t u m R')
s,c=sc(t); w,y=sc(u)
# varying m; sin and cos evaluated by half-angle substitution
def der(expr):
    return S.cancel(expr.diff(m)+(1+u**2)/2*expr.diff(u))
B=(1-m*y/w)
L=m*m/w**2-1
q=S.Symbol('q')
Q=m-q*(L+2*B)+q**3*B*L
check("mixed cubic endpoint",Q.subs(q,y/w)-B*(m*w-y*(1-m*m*y*y/w**2))/w**3)
check('L-B convexity',der(der(m*m+m*w*y-2*w**2))-4*w*(w-m*y))
sa=s*y+c*w;ca=c*y-s*w
f=m*ca/w
check('mixed reduction', (m*2*(c-f)/(1-f*f)*sa**2/w**2-2*B*ca/w)
    -2*sa**3*Q.subs(q,ca/sa)/(w*(1-f*f)))
# M=m*r, r^2=(h^2+k^2-2hk cos m)/sin^2 m
h,k=S.symbols('h k')
E=(h*h+k*k-2*h*k*y)/(w*w)
def rad1(F):return S.cancel(der(F).subs({h:sa/s,k:1})*s/2)
rp=rad1(E)
rpp=S.cancel((der(der(E)).subs({h:sa/s,k:1})/2-rp**2)*s)
check('H',1/s+m*rp-(1-c*f)/s)
K=m/s+c*f*(sa/w-2*B/(m*s))
check('K',2*rp+m*rpp-K)
check('M_k',m*E.diff(k).subs({h:sa/s,k:1})*s/2+f)
v=s*w/(c*y)
check('P decomposition',K/f-(w/y/(s*c*(1-v))-2*c*B/(m*s)+c*c+s*c*y/w))
A=m*y/w; C=-c; g=-f; p=C*g
check('N decomposition',m*s*K-(p*(1-p)+m**2*(1-3*p*B/m**2)))
check('N projection',p-(C*C*A+m*s*C))
G=m*(1+2*y*y)-3*w*y
check('G derivative',der(G)-4*w*(w-m*y))
check('G comparison',G-m**3*w*w/4-m*w*w*(1-3*A*B/m**2-m*m/4))
r=S.Rational
assert r(2,1)/r('3.14')<r('.637')
assert r('.637')**2+r('.77')**2<1
assert r('1.274')<r('.83')*2*r('.77')
assert r('.637')**2<r('1.06')**2*(1-r('.637'))
assert (r('.64')*r('.83')/(1-r('.64')*r('.83')))**2<r(4,3)
assert (r('.64')/(1-r('.64')))**2<r(4,3)*(1+2*r('.83')**2)
assert 27< (4*r('.57'))**4
assert r(3,4)+r(3,4)**3/3>r(20,23)
assert r('.83')*(r('1.06')+(1-r('1.06')*r(2,3)*r(23,20))*r(3,4))<1
assert r('.83')*(r('.57')+r('1.06')*(1+r(23,20)**2)/4)<1
print('ok rational constants')
