"""Independent certificate replay. Only Python standard library. Do not disable assertions."""
import math,json,gzip,heapq
from pathlib import Path
if not __debug__: raise RuntimeError('Enable assertions')
with gzip.open(Path(__file__).with_name('finite.json.gz'),'rt') as src:
    P,F=json.load(src)
P=list(map(tuple,P)); N=len(P)
assert all(len(p)==2 and all(type(x)==int for x in p) for p in P)
assert len(set(P))==N
def sub(i,j):
    x,y=P[i];u,v=P[j];return (x-u,y-v)
def norm(p):return p[0]**2+p[1]**2
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def turn(i,j,k):return cross(sub(j,i),sub(k,i))
def circle(i,j,k,l):
    a,b,c=sub(i,l),sub(j,l),sub(k,l)
    return norm(a)*cross(b,c)+norm(b)*cross(c,a)+norm(c)*cross(a,b)
def hull(order):
    q=[]
    for i in order:
        while len(q)>1 and turn(q[-2],q[-1],i)<0:q.pop()
        q.append(i)
    return q[:-1]
ids=sorted(range(N),key=P.__getitem__)
rim=hull(ids)+hull(ids[::-1])
assert len(set(rim))==len(rim)
boundary=set(zip(rim,rim[1:]+rim[:1]))
opp={}
for i,j,k in F:
    assert all(type(a)==int and 0<=a<N for a in (i,j,k))
    assert turn(i,j,k)>0
    for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
        assert (a,b) not in opp
        opp[a,b]=c
assert set(i for i,j in opp)==set(ids)
assert {(i,j) for i,j in opp if (j,i) not in opp}==boundary
assert len(F)==2*N-2-len(rim)
G=[[] for _ in P];flat=0
for (i,j),k in opp.items():
    if (j,i) in opp:
        if j<i:continue
        det=circle(i,j,k,opp[j,i])
        assert det<=0
        flat+=int(det==0)
    w=math.isqrt(norm(sub(i,j)))
    G[i].append((j,w));G[j].append((i,w))
d=[None]*N;d[0]=0;Q=[(0,0)]
while Q:
    dist,i=heapq.heappop(Q)
    if dist!=d[i]:continue
    for j,w in G[i]:
        if d[j] is None or d[j]>dist+w:
            d[j]=dist+w
            heapq.heappush(Q,(d[j],j))
assert all(t is not None for t in d)
assert d[0]==0 and all((d[i]-d[j])**2<=norm(sub(i,j)) for i,j in opp)
den=math.isqrt(norm(sub(1,0)))+1
assert den**2>norm(sub(1,0))
assert d[1]*10**8>159332868*den
print('sites',N,'faces',len(F),'hull',len(rim),'flat internal edges',flat)
print('strict lower bound',d[1],'/',den,'> 1.59332868')

