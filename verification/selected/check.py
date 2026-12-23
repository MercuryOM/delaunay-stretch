"""Partial, Lean-free checks of the paper. Python 3 standard library. No -O."""
import csv, hashlib, sys
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb, factorial
if sys.flags.optimize: raise RuntimeError("Disable -O to run exact checks")
V=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
def rows(f,sep=','):
 p=V/f
 print(f,hashlib.sha256(p.read_bytes()).hexdigest())
 return list(csv.DictReader(p.read_text(encoding='utf-8-sig').splitlines(),delimiter=sep))
print('Table 2. Assumes the quoted coordinate boxes and radii.')
sites=[list(map(F,x.split())) for x in ['-0.0226 0.0907 0.094','0.1856 0.0855 0.205','-0.4057 -1.3041 1.366','1.6018 -1.6767 2.32']]
for sx,sy in product([1,-1],repeat=2):
 lo,hi=F(0),F(1)
 for x,y,r in sites:
  # An upper bound on the true RHS plus coordinate error, for |n|_1=1
  threshold=F('0.0201')+(r+F('0.02'))**2/8
  a=sx*x-sy*y
  z=(threshold-sy*y)/a
  if a>0: hi=min(hi,z)
  else: lo=max(lo,z)
 assert lo>hi
 print((sx,sy),'impossible: t >=',lo,'and t <=',hi)
r=rows('cases.tsv','\t')
A={(i,j) for i in range(8) for j in range(i,40)}
B={(i,j) for i in range(8,16) for j in range(i,48)}
assert A.isdisjoint(B) and len(A)==len(B)==292
assert len(r)==584 and A|B=={(int(x['i']),int(x['j'])) for x in r}
print('Index only: 292 + 292 distinct pairs')
r=rows('tables/rays.csv')
assert len(r)==322
assert len({(x['sequence'],int(x['truncated_index'])) for x in r})==322
assert set(x['sequence'] for x in r)=={'C','B','T','U','W0','P0','R0'} and all(0<=int(x['truncated_index'])<46 for x in r)
print('ray table:',sorted(set(x['sequence'] for x in r)), 'max |sigma|',max(abs(F(x['sigma'])) for x in r))
assert max(abs(F(x['sigma'])) for x in r)<=1
# Sine and cosine, arguments 0..2.5. Taylor stops at degree 30, error <= x^31/31!
def trig(x,odd):
 assert 0<=x<=F('2.5')
 p=sum((-1)**(i//2)*x**i/factorial(i) for i in range(odd,31,2))
 err=x**31/factorial(31)
 return p-err,p+err
# Use elementary bounds on pi; bracket the unique zero of cos X-X.
L0,L1=F('1.57079632679'),F('1.57079632680')
x0,x1=F('.73908513321'),F('.73908513322')
assert trig(x0,0)[0]>x0 and trig(x1,0)[1]<x1
assert x1-F('.447')*L0<F('.037') and 1+x1/L0<F('1.47052')
# D=b-alpha is nondecreasing through b=L+X, as b+alpha<=pi.
# D>=d iff sin(b-d)+sin(b)>=d by monotonicity of a+sin(a).
def test(b,d,above):
 assert b>d>0
 val=trig(b-d,1)[0 if above else 1]+trig(b,1)[0 if above else 1]-d
 assert val>0 if above else val<0
 print('D(b)', '>' if above else '<',d,'at',b,'sign margin (display approximation)',float(abs(val)))
test(F('1.447')*L0,F('.9405')*L1,True)
assert 2*x1/L0<F('.94105')
d0,d1=F('.9405'),F('.94105')
assert F('.483')-d1>=-F('.4581') and F('.458')-d0<=-F('.4825')
assert F('.458')-d1>=-F('.4831') and F('.483')-d0<=-F('.4575')
for g,t in product([F('-.483'),F('-.458')],[d0,d1]):
 assert 80*abs(g+t/2)<=2-t
print('B.4 last interval: angular inequalities OK')
test(F('.712233165885'),F('.6828788'),False)
test(F('.712273165885'),F('.682911'),True)
assert F('.2838966')+F('.3989823')>F('.6828788') and F('.2839186')+F('.3989923')<F('.682911')
assert F('.2839186')-F('.283907624545')<F('.00002') and F('.283907624545')-F('.2838966')<F('.00002')
print('B.5 omitted rectangle: inclusion in Q given the quoted rectangle, not coverage of the complement')
r=rows('tables/profile.csv')
I=range(10)
keys=list(product(I,repeat=3))
P={tuple(int(row[k]) for k in 'ijk'):int(row['integer']) for row in r}
assert len(r)==1000 and set(P)==set(keys) and all(int(row['denominator'])==2**44 for row in r)
assert all(v==0 for (i,j,k),v in P.items() if (i+k)%2==0)
def norm(weight):
 return F(sum(abs(v)*weight(i,j,k) for (i,j,k),v in P.items()),2**44)
p=norm(lambda i,j,k:1);pa=norm(lambda i,j,k:i*i)/L0;py=norm(lambda i,j,k:k*k)
print('Chebyshev l1 and weighted derivative bounds:',p,pa,py)
print('for readability only',*[float(z) for z in (p,pa,py)])
assert p<F("1.76")

# Bernstein conversion in three coordinates: a*=1-a/L in [0,1], g/L,y in [-1,1].
# T_n(a*), T_n(2t-1) via the Chebyshev recurrence, then degree-9 elevation.
def matrix(start):
 polys=[[1]+[0]*9,[start,1-start]+[0]*8]
 for j in range(2,10):
  p,q=polys[-1],polys[-2]
  polys.append([2*(start*p[i]+((1-start)*p[i-1] if i else 0))-q[i] for i in I])
 return [[sum(c*comb(j,k)*(factorial(9)//comb(9,k)) for k,c in enumerate(p) if k<=j) for p in polys] for j in I]
def change(A,j,M):
 B=[0]*1000
 for k in range(1000):
  if k//j%10:continue
  u=A[k:k+j*10:j]
  for l,row in enumerate(M):B[k+j*l]=sum(a*b for a,b in zip(row,u))
 return B
coeff=[P[k] for k in keys]
for stride,start in [(100,0),(10,-1),(1,-1)]:coeff=change(coeff,stride,matrix(start))
den=2**44*factorial(9)**3
def halves(A,j):
 a=[0]*1000;b=a.copy()
 for k in range(1000):
  if k//j%10:continue
  r=A[k:k+10*j:j]
  for i in I:
   a[k+i*j]=r[0]<<(9-i); b[k+(9-i)*j]=r[-1]<<(9-i)
   r=[x+y for x,y in zip(r,r[1:])]
 return a,b
stats={}
def verify(A,vol,level=0):
 # vol_i = 2^number of bisections. Derivative control differences of a degree-9 polynomial.
 d=den*2**(9*level)
 dx=[(v-u)*(9*vol[0]) for u,v in zip(A,A[100:])]
 dy=[(v-u)*(9*vol[2]) for z,(u,v) in enumerate(zip(A,A[1:])) if z%10!=9]
 if min(dx)>=0 and max(dx)<=4*L0*d and max(max(dy),-min(dy))<=30*d:
  stats[level]=1+stats.get(level,0)
  return
 if level>=51: raise ValueError(('unresolved',min(dx)/d,max(dx)/d,min(dy)/d,max(dy)/d))
 j=level%3
 w=vol.copy();w[j]*=2
 for h in halves(A,[100,10,1][j]):verify(h,w,level+1)
verify(coeff,[1,1,1])
assert sum(F(n,2**i) for i,n in stats.items())==1
print('Bernstein: -4 <= derivative_a <= 0 and abs(derivative_y) <= 15 on the full acute domain.')
print('leaf counts by binary depth',stats,'total',sum(stats.values()))


# At a=0 the normalized first coordinate is 1; only the final face is needed.
# Divide only the remaining two variables. Deduce P>=-0.1 via derivative_a >= -4.
def face(A,d,level=0):
 if min(A[900:])>=0: return 1
 if level>24: raise ArithmeticError('not resolved')
 return sum(face(x,d*512,level+1) for x in halves(A,[10,1][level%2]))
nface=face(coeff,den)
assert 4*L1/400<F('.1')
print('Nonnegative P at a=0 on',nface,'face rectangles. Hence P>=-0.1 for 0<=a/L<=1/400.')
# Second calculation with a stronger margin for the four sites.
# Exact minimax of the upper envelope over [0,1] via all pair intersections.
from itertools import combinations
for sx,sy in product([1,-1],repeat=2):
 lines=[(sx*x-sy*y,sy*y-F('.0201')-(r+F('.0201'))**2/8) for x,y,r in sites]
 trials={F(0),F(1)}
 for (a,b),(c,d) in combinations(lines,2):
  if a!=c and 0<=(d-b)/(a-c)<=1: trials.add((d-b)/(a-c))
 margin,t=min((max(a*t+b for a,b in lines),t) for t in trials)
 print('Stronger Table 2 check',sx,sy,'minimum margin',margin,float(margin),'at',t)
 assert margin>F('.0064')
