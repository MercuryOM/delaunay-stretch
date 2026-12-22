"""Check an explicit finite example using only exact integer arithmetic.

See FINITE.md for the geometry and the proof of general position. Coordinates
in the compressed data are seeds. The points of the example are the transformed
integer points returned by positions(). No numeric geometry library is needed.
"""
import argparse
import gzip
from hashlib import sha256
import heapq
import json
from math import isqrt
from pathlib import Path

BASE = Path(__file__).resolve().parent
SCALE = 10**40
UNIT = 10**16
LO = 15934984961922005
HI = LO + 1

def check(test,why):
    if not test:
        raise ValueError(why)

def positions(seeds):
    n = len(seeds)
    check(4*n**7 < SCALE, 'modular separation')
    # The offset vectors (i,i^2), i=1,...,n, prevent every zero
    # orientation and incircle determinant modulo SCALE.
    return [(SCALE*x+i,SCALE*y+i*i) for i,(x,y) in enumerate(seeds,1)]

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def sq(a,b):
    return (a[0]-b[0])**2+(a[1]-b[1])**2

def incircle(a,b,c,d):
    # Determinant with columns x, y, x^2+y^2, 1. A positive sign
    # means that d is inside the circumcircle of the CCW triangle abc.
    return sq(a,d)*area(d,b,c)+sq(b,d)*area(d,c,a)+sq(c,d)*area(d,a,b)

def convex_boundary(P):
    def half(order):
        hull = []
        for i in order:
            while len(hull)>1 and area(P[hull[-2]],P[hull[-1]],P[i])<=0:
                hull.pop()
            hull.append(i)
        return hull[:-1]
    order = sorted(range(len(P)),key=P.__getitem__)
    return half(order)+half(reversed(order))

def triangulation(P,faces):
    n = len(P)
    check(n>=3 and len(set(P))==n,'repeated or missing points')
    hull = convex_boundary(P)
    h = len(hull)
    check(h>=3 and len(set(hull))==h,'hull vertices')
    rim = set(zip(hull,hull[1:]+hull[:1]))
    check(len(faces)==2*n-2-h,'face count')
    opposite = {}
    area_sum = 0
    for a,b,c in faces:
        check(all(type(i) is int and 0<=i<n for i in (a,b,c)),'vertex index')
        v = area(P[a],P[b],P[c])
        check(v>0,'nonpositive orientation')
        area_sum += v
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            check((i,j) not in opposite,'repeated directed side')
            opposite[i,j]=k
    check({a for a,b in opposite}==set(range(n)),'unused vertex')
    check({(a,b) for a,b in opposite if (b,a) not in opposite}==rim,
          'uncancelled edges must form the oriented hull')
    check(sum(area((0,0),P[a],P[b]) for a,b in rim)==area_sum,'area mismatch')
    graph=[[] for p in P]
    inner = 0
    for (a,b),c in opposite.items():
        if (b,a) in opposite:
            if a>b:
                continue
            d = opposite[b,a]
            check(incircle(P[a],P[b],P[c],P[d])<0,'Delaunay condition')
            inner += 1
        w = isqrt(sq(P[a],P[b]))
        graph[a].append((b,w))
        graph[b].append((a,w))
    check(inner+h==3*n-3-h,'edge count')
    print('Vertices',n,'triangles',len(faces),'hull vertices',h,'edges',inner+h)
    print('Strict interior-edge incircle tests',inner)
    return graph

def propose(graph,s):
    """The two final certificates do not depend on correctness of this search."""
    label = [None]*len(graph)
    parent = [None]*len(graph)
    label[s]=0
    heap=[(0,s)]
    while heap:
        d,i = heapq.heappop(heap)
        if d!=label[i]:
            continue
        for j,w in graph[i]:
            if label[j] is None or d+w<label[j]:
                label[j],parent[j]=d+w,i
                heapq.heappush(heap,(d+w,j))
    return label,parent

def verify_distance(P,graph,s,t):
    label,parent = propose(graph,s)
    check(label[s]==0 and all(type(d) is int for d in label),'invalid labels')
    # A lower certificate valid on every path.
    for i,adj in enumerate(graph):
        for j,_ in adj:
            if i<j:
                check((label[j]-label[i])**2<=sq(P[i],P[j]),'edge inequality')
    # An upper certificate using an explicit path.
    path=[t]
    total=0
    while path[-1]!=s:
        i=path[-1]
        j=parent[i]
        check(j is not None and any(k==j for k,_ in graph[i]),'missing path edge')
        w2=sq(P[i],P[j])
        w=1+isqrt(w2)
        check(w*w>w2,'edge length upper bound')
        total+=w
        path.append(j)
        check(len(path)<=len(graph),'path length')
    path.reverse()
    chord=sq(P[s],P[t])
    check(label[t]>0 and chord>0,'positive lengths')
    check(LO**2*chord < (UNIT*label[t])**2,'strict ratio lower bound')
    check((UNIT*total)**2 < HI**2*chord,'strict ratio upper bound')
    print('Terminals',s,t,'indices start at zero')
    print('Edges in the upper certificate',len(path)-1)
    print('Label difference',label[t])
    print('Path length strictly below',total)
    print('Squared terminal distance',chord)
    print('1.5934984961922005 < shortest-path ratio < 1.5934984961922006')
    return path

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--save-path',type=Path,help='Optional new file for the upper-bound path')
    args=ap.parse_args()
    data=BASE/'finite-seeds.json.gz'
    check(sha256(data.read_bytes()).hexdigest()=='8045019f6a77bd75a98fcfaa2c30115221086677e46c191b1374aa9372525e4e','unexpected input bytes')
    with gzip.open(data,'rt',encoding='ascii') as f:
        A=json.load(f)
    points=A['points']
    check(all(len(x)==2 and all(type(t) is int for t in x) for x in points),'integer coordinates')
    s,t=A['source'],A['target']
    check(all(type(i) is int and 0<=i<len(points) for i in (s,t)) and s!=t,'terminals')
    P=positions(points)
    graph=triangulation(P,A['faces'])
    path=verify_distance(P,graph,s,t)
    if args.save_path:
        with args.save_path.open('x',encoding='ascii') as f:
            json.dump(path,f)

if __name__=='__main__':
    main()

