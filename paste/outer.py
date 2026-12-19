"""Offline replay. Python 3.13, python-flint 0.9.0, numpy, GCC x86-64 with AVX2/OpenMP."""
import json,sys,subprocess,struct,platform,os
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
from math import nextafter,inf
import flint,numpy as np
from bern import generate
if not __debug__: raise RuntimeError("Enable assertions")
base=Path(__file__).resolve().parent
def main():
    print('environment',platform.platform(),sys.version,flint.__version__,np.__version__,flush=True)

    data=json.loads((base/'profile.json').read_text(encoding='utf8'))
    u=Fraction(data['target'])
    assert Fraction('1.59')<u<Fraction('1.594')
    # The Bernstein bounds use the rational level directly. The binary switch check uses a smaller level.
    v=nextafter(float(u),-inf)
    assert Fraction.from_float(v)<u
    assert 0<data['shift']<=50
    a=np.array(data['coef'],dtype=object)
    assert a.ndim==3 and all(2<=n<=12 for n in a.shape)
    assert all(type(t)==int and abs(t)<2**52 for t in a.flat)
    print('level',u,data['target'],'switch check',v.hex(),flush=True)
    with TemporaryDirectory() as temp:
        p=Path(temp)
        with open(p/'profile.bin','wb')as f:
            f.write(struct.pack('<3i',*a.shape))
            f.write((np.array(a,dtype='<f8')/2**data['shift']).tobytes())
            f.write(struct.pack('<d',v))
        generate(base,p/'bern.bin')
        compiler=os.environ.get('CXX','g++')
        print(subprocess.check_output([compiler,'--version'],text=True).splitlines()[0],flush=True)
        for which,flags,filename in [('subdivide',[],'bern.bin'),('switch',['-mavx2','-frounding-math','-ffp-contract=off','-fopenmp'],'profile.bin')]:
            exe=p/(which+'.exe')
            subprocess.run([compiler,'-std=c++20','-O3',*flags,str(base/(which+'.cpp')),'-o',str(exe)],check=True)
            subprocess.run([str(exe),str(p/filename)],check=True)
    print('PASS: outer polynomial inequalities excluding central window at',u,flush=True)
if __name__=='__main__':main()
