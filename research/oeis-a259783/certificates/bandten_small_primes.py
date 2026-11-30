"""Search for smaller characteristic witnesses that can shrink a Lean certificate."""
from ctypes import CDLL, POINTER, Structure, byref, c_long, c_ulong
from pathlib import Path
import json
import subprocess
import sys

base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'flint-dep'))
import flint
lib=CDLL(str(next((Path(flint.__file__).parent/'.dylibs').glob('libflint*.dylib'))))
class Poly(Structure):
    _fields_=[('coeffs',POINTER(c_ulong)),('alloc',c_long),('length',c_long),('modulus',c_ulong*3)]
class State(Structure):
    _fields_=[('npoints',c_long),('polys',Poly*7)]
lib.nmod_berlekamp_massey_V_poly.restype=POINTER(Poly)
order=92890
source=(base/'bandwidth_ten.cpp').read_text().replace('prime = 65521','prime = CHARACTERISTIC')
assert 'CHARACTERISTIC' in source
cpp=base/'bandten-prime-transfer.cpp'
cpp.write_text(source)
ref=[tuple(map(int,line.split())) for line in (base/'bandten-bfile.txt').read_text().splitlines() if line.strip() and not line.startswith('#')]
assert len(ref)==176
for p in [3,5,7,11,17,257]:
    exe=base/('bandten-at-'+str(p))
    seqfile=base/('bandten-small-'+str(p)+'.txt')
    if not seqfile.exists():
        subprocess.run(['c++','-O3','-std=c++17',f'-DCHARACTERISTIC={p}',str(cpp),'-o',str(exe)],check=True)
        with (base/('bandten-small-'+str(p)+'.log')).open('w') as log:
            subprocess.run([str(exe),str(2*order+25),str(seqfile)],stderr=log,check=True)
    seq=list(map(int,seqfile.read_text().split()))
    assert len(seq)==2*order+25 and all(seq[n]==a%p for n,a in ref)
    num=2*order
    x=State();addr=byref(x);lib.nmod_berlekamp_massey_init(addr,c_ulong(p))
    lib.nmod_berlekamp_massey_add_points(addr,(c_ulong*num)(*seq[:num]),c_long(num))
    lib.nmod_berlekamp_massey_reduce(addr)
    v=lib.nmod_berlekamp_massey_V_poly(addr).contents
    co=v.coeffs[:v.length]
    lib.nmod_berlekamp_massey_clear(addr)
    q=flint.nmod_poly(co[::-1],p)
    q=q*pow(int(q[0]),-1,p)
    s=flint.nmod_poly(seq,p)
    numerator=flint.nmod_poly((q*s).coeffs()[:len(seq)],p)
    gcd=int(numerator.gcd(q).degree())
    record={'p':p,'degree':q.degree(),'numerator':numerator.degree(),'coprime':gcd==0,'verified_terms':len(seq)}
    print(json.dumps(record),flush=True)
    if q.degree()==order and numerator.degree()<order and gcd==0:
        break
