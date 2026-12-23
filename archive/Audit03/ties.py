if not __debug__: raise RuntimeError('Enable assertions')
"""Adversarially add every diagonal of all cocircular faces at once."""
import gzip, json, heapq, math
from collections import defaultdict
from pathlib import Path
P,T=json.loads(gzip.decompress((Path(__file__).resolve().parents[1]/'finite/finite.json.gz').read_bytes()))
def row(i):
    x,y=P[i];return (x,y,x*x+y*y)
def plane(t):
    a,b,c=map(row,t)
    v=[x-y for x,y in zip(b,a)];w=[x-y for x,y in zip(c,a)]
    n=[v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0]]
    assert n[2]>0
    n.append(-sum(i*j for i,j in zip(n,a)))
    g=math.gcd(*n)
    return tuple(i//g for i in n)
groups=defaultdict(set)
E=set()
for t in T:
    groups[plane(t)].update(t)
    for i in range(3):E.add(tuple(sorted((t[i],t[i-1]))))
old=len(E)
for V in groups.values():
    if len(V)>3:E.update((a,b) for a in V for b in V if a<b)
def dd(i,j):
    x,y=P[i];u,v=P[j];return (x-u)**2+(y-v)**2
G=[[] for p in P]
for i,j in E:
    w=math.isqrt(dd(i,j))
    G[i].append((w,j));G[j].append((w,i))
d=[10**50]*len(P);d[0]=0;q=[(0,0)]
while q:
    x,i=heapq.heappop(q)
    if x!=d[i]:continue
    for w,j in G[i]:
        if x+w<d[j]:
            d[j]=x+w;heapq.heappush(q,(x+w,j))
assert max(d)<10**50 and all((d[i]-d[j])**2<=dd(i,j) for i,j in E)
D=math.isqrt(dd(0,1))+1
print('faces',len(groups),'maximum size',max(map(len,groups.values())),'original edges',old,'added',len(E)-old)
print('supergraph bound',d[1],D,d[1]/D,'exceeds 1.59332868',d[1]*100000000>159332868*D)


assert d[1]*10**8 > 159332868*D and D**2 > dd(0,1)
