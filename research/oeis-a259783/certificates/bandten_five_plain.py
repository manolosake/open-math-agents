"""Verify the width-ten Padé identities using Python integers and byte packing only."""
import json
from pathlib import Path

base=Path(__file__).resolve().parent
p=5
def read(name):
    values=list(map(int, (base/name).read_text().splitlines()))
    assert all(0 <= t < p for t in values)
    return values

def product(f,g):
    # Each exact coefficient is below 2^24, so ordinary integer multiplication has no digit carry.
    assert min(len(f),len(g))*(p-1)**2 < 2**24
    pack=lambda v:int.from_bytes(b''.join(x.to_bytes(3,'little') for x in v),'little')
    data=(pack(f)*pack(g)).to_bytes(3*(len(f)+len(g)-1),'little')
    return [int.from_bytes(data[i:i+3],'little') % p for i in range(0,len(data),3)]

s=read('bandten-small-5.txt'); P=read('bandten-five-P.txt'); Q=read('bandten-five-Q.txt')
u=read('bandten-five-U.txt');v=read('bandten-five-V.txt'); d=92890
assert len(s)==185805 and (base/'bandten-pairs-at-five.txt').read_bytes()==(base/'bandten-small-5.txt').read_bytes()
assert Q[0]==1 and Q[-1]!=0 and len(Q)==d+1 and len(P)-1<d
QF=product(Q,s)
assert QF[:len(s)]==P+[0]*(len(s)-len(P))
UP=product(u,P);VQ=product(v,Q)
assert all(((UP[i] if i<len(UP) else 0)+(VQ[i] if i<len(VQ) else 0))%p==int(i==0) for i in range(max(len(UP),len(VQ))))
print(json.dumps({'verified':True,'modulus':p,'identical_transfer_terms':len(s),'degP':len(P)-1,'degQ':d,'modular_product_zeros':len(s)-len(P),'bezout_identity':True}))
