"""Build a Padé certificate for the width-ten counting sequence, then check it by polynomial identities."""
from pathlib import Path
import ctypes as c
import hashlib
import json
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / 'flint-dep'))
import flint
from flint import nmod_poly

prime, order = 65521, 92890
residues = list(map(int, (base / 'bandten-residues.txt').read_text().split()))
assert len(residues) >= 2*order + 1
assert all(0 <= x < prime for x in residues)
reference = [tuple(map(int, line.split())) for line in (base/'bandten-bfile.txt').read_text().splitlines() if line.strip() and not line.startswith('#')]
assert len(reference)==176 and all(residues[n]==x%prime for n,x in reference)
# The C API produces a candidate. Only the separately verified identities below enter the proof.
import ctypes.util
wheel_lib = list((Path(flint.__file__).parent/'.dylibs').glob('libflint*.dylib'))
lib = c.CDLL(str(wheel_lib[0]) if wheel_lib else ctypes.util.find_library('flint'))
class Poly(c.Structure):
    _fields_=[('coeffs', c.POINTER(c.c_ulong)), ('alloc',c.c_long), ('length',c.c_long), ('modulus',c.c_ulong*3)]
class BMState(c.Structure):
    _fields_=[('npoints',c.c_long), ('polys',Poly*7)]
state=BMState(); pointer=c.byref(state)
length=2*order
values=(c.c_ulong*length)(*residues[:length]);lib.nmod_berlekamp_massey_init(pointer,c.c_ulong(prime))
lib.nmod_berlekamp_massey_add_points(pointer, values, c.c_long(length))
lib.nmod_berlekamp_massey_reduce(pointer)
lib.nmod_berlekamp_massey_V_poly.restype=c.POINTER(Poly)
poly=lib.nmod_berlekamp_massey_V_poly(pointer).contents
coefficients=poly.coeffs[:poly.length]
lib.nmod_berlekamp_massey_clear(pointer)
print('Unnormalized polynomial length:',len(coefficients),flush=True)
assert len(coefficients)==order+1
D=nmod_poly([int(x)*pow(coefficients[-1], -1, prime)%prime for x in reversed(coefficients)],prime)
s=nmod_poly(residues,prime)
product=(D*s).coeffs()
P=nmod_poly(product[:order],prime)
assert all(int(x)==0 for x in product[order:len(residues)])
assert D[0]==1 and D.degree()==order and P.degree()<order
assert P.gcd(D)==nmod_poly([1],prime)
def dump_poly(path,polynomial):
    data=''.join(str(int(x))+'\n' for x in polynomial.coeffs()).encode()
    (base/path).write_bytes(data)
    return hashlib.sha256(data).hexdigest()
report={'modulus':prime,'terms':len(residues),'comparison_with_OEIS':len(reference), 'denominator_degree':D.degree(),'numerator_degree':P.degree(),'denominator_constant':int(D[0]),'denominator_leading':int(D[D.degree()]),'numerator_leading':int(P[P.degree()]), 'gcd':1,'denominator_sha256':dump_poly('bandten-Q.txt',D),'numerator_sha256':dump_poly('bandten-P.txt',P),'residues_sha256':hashlib.sha256((base/'bandten-residues.txt').read_bytes()).hexdigest()}
(base/'bandten-pade.json').write_text(json.dumps(report,indent=2)+'\n');print(report)
