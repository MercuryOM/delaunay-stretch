from pathlib import Path
import sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'core'))
from asym import *
import struct,json,os,subprocess
from math import nextafter,inf
from tempfile import TemporaryDirectory
from functools import lru_cache
def bounds(v):
    a=nextafter(float(v.lower()),-inf);b=nextafter(float(v.upper()),inf)
    assert A(a)<v and A(b)>v
    return a,b
def central_small(U):
    # Parameter enclosure for the switch near the symmetric contact.
    end=A('.037')
    for i in range(128):
        d=end*hull(i,i+1)/128
        b=L+X-d;a=ang(b);D=b-a
        s=A('.0125')*A(0,1)
        g=-D/2+(2*L-D)*s;h=-g-D
        C=g.cos();R=h.cos()
        y=-1+A('1.49')*(a.sin()*R/(b.sin()*C)).min(A(1))
        v=-1+A('1.49')*(b.sin()*C/(a.sin()*R)).min(A(1))
        q=g+b.sin()-A('.16')*d
        for z,x,w in [(g,2*L-b,y),(h,a,v)]:
            assert A('-.837')<z<A('.55') and z+x.sin()>A('-.46') and w>A('.24')
            assert -U*z.sin()>1
        assert abs(q)<A('.042')
        assert A('.16')*d-b.sin()>A('-.763') and -a.sin()-A('.16')*d>A('-.763')
        assert (2*L-b).sin()-BETA<A('.16')*d
    print('central projection bounds passed')
def preparatory():
    T=Table(hull(UL,UH));signboxes(T);local(T);grid(T)
    B=Back(T);check_back(B);central_bound(B)
    central_small(T.U)
    return T,B
def build(temp,T,B):
    with open(temp/'table.bin','wb') as f:
        for i in range(-1802,1221):
            g=A(i)/2048
            k,t,h=B.value(g)
            if g<A('-.81'):
                k-=TILT*(-g-A('.81'))
                t+=TILT
            assert k.rad()<A('1e-9') and t.rad()<A('1e-8')
            f.write(struct.pack('<4d',*bounds(k),*bounds(t)))
    import numpy as np
    j=json.loads((root/'profile.json').read_text())
    x=np.array(j['coef'],object)
    assert x.shape==(10,10,10) and 0<j['shift']<50
    assert all(type(v)==int and abs(v)<2**52 for v in x.flat)
    (temp/'profile.bin').write_bytes(struct.pack('<3i',*x.shape)+(x.astype('<f8')/2**j['shift']).tobytes())
if __name__=='__main__':
    variant='--alternate' in sys.argv
    if variant:ctx.prec=244
    T,B=preparatory()
    with TemporaryDirectory() as t:
        p=Path(t);build(p,T,B)
        sys.stdout.flush()
        exe=p/'seam.exe'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-mavx2','-frounding-math','-ffp-contract=off','-fopenmp',str(root/('alt_seam.cpp' if variant else 'seam.cpp')),'-o',str(exe)],check=True)
        subprocess.run([str(exe),str(p/'profile.bin'),str(p/'table.bin')],check=True)
        print('PASS: sharp comparison, interfaces and mixed cases')

