"""Verify the width-ten Padé identities using Python integers and byte packing only."""
import json
from pathlib import Path

base=Path(__file__).resolve().parent
p=65521
def read(name):
    values=list(map(int, (base/name).read_text().splitlines()))
    assert all(0 <= t < p for t in values)
    return values

def product(f,g):
    # Each exact coefficient is below 2^56, so ordinary integer multiplication has no digit carry.
    assert min(len(f),len(g))*(p-1)**2 < 2**56
    pack=lambda v:int.from_bytes(b''.join(x.to_bytes(7,'little') for x in v),'little')
    data=(pack(f)*pack(g)).to_bytes(7*(len(f)+len(g)-1),'little')
    return [int.from_bytes(data[i:i+7],'little') % p for i in range(0,len(data),7)]

s=read('bandten-residues.txt'); P=read('bandten-P.txt'); Q=read('bandten-Q.txt')
u=read('bandten-U.txt');v=read('bandten-V.txt'); d=92890
assert len(s)==185805 and (base/'bandten-pairs.txt').read_bytes()==(base/'bandten-residues.txt').read_bytes()
assert Q[0]==Q[-1]==1 and len(Q)==d+1 and len(P)-1<d
QF=product(Q,s)
assert QF[:len(s)]==P+[0]*(len(s)-len(P))
UP=product(u,P);VQ=product(v,Q)
assert all(((UP[i] if i<len(UP) else 0)+(VQ[i] if i<len(VQ) else 0))%p==int(i==0) for i in range(max(len(UP),len(VQ))))
print(json.dumps({'verified':True,'modulus':p,'identical_transfer_terms':len(s),'degP':len(P)-1,'degQ':d,'modular_product_zeros':len(s)-len(P),'bezout_identity':True}))
