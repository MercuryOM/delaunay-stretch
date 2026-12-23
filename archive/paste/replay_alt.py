"""Replay with the second interval multiplication and initial partition."""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
import sys,subprocess,os,struct,json
import numpy as np
from math import nextafter,inf
if not __debug__:raise RuntimeError("Enable assertions")
b=Path(__file__).resolve().parent
j=json.loads((b/"profile.json").read_text())
u=Fraction(j["target"]);target=nextafter(float(u),-inf)
assert Fraction.from_float(target)<u
a=np.asarray(j["coef"],object)
assert a.ndim==3 and all(type(x)==int and abs(x)<2**52 for x in a.flat)
assert 0<j['shift']<=50
with TemporaryDirectory() as t:
    fn=Path(t)/'coeff.bin'
    fn.write_bytes(struct.pack('<3i',*a.shape)+(np.asarray(a,'<f8')/2**j['shift']).tobytes()+struct.pack('<d',target))
    cmd=Path(t)/'alt.exe'
    subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-mavx2','-frounding-math','-ffp-contract=off','-fopenmp',str(b/'alt_switch.cpp'),'-o',str(cmd)],check=True)
    subprocess.run([str(cmd),str(fn)],check=True)

