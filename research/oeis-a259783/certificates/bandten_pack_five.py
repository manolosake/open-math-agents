"""Generate a compact exact polynomial certificate over F5 for Lean's kernel."""
from pathlib import Path
from hashlib import sha256
import json

base=Path(__file__).resolve().parent
src={"s":"bandten-small-5.txt",**{x.lower():"bandten-five-"+x+".txt" for x in ("P","Q","U","V")}}
def pack(values):
    raw=bytearray()
    for k in range(0,len(values),8):
        value=sum(c<<(3*i) for i,c in enumerate(values[k:k+8]))
        raw.extend(value.to_bytes(3,'little'))
    return int.from_bytes(raw,'little')
out=["import Mathlib","","namespace BandwidthFiveData","",
"""def recode (source target modulus : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % (1 <<< source) % modulus
  | k+1, x =>
    if x=0 then 0 else
      let split := source*(1 <<< k)
      let a := recode source target modulus k (x % (1 <<< split))
      let b := recode source target modulus k (x >>> split)
      a + (b <<< (target*(1 <<< k)))

def wide (x : ℕ) := recode 3 24 5 18 x
def reduced (x : ℕ) := recode 24 3 5 18 x
"""]
def literal(z):
    digits=format(z,'x')
    def go(h):
        if len(h)<=256:
            return '0x'+(h.lstrip('0') or '0')
        split=(len(h)+1)//2
        return '('+go(h[split:])+' + ('+go(h[:split])+' <<< '+ str(4*(len(h)-split))+'))'
    return go(digits)
v={}
for name,file in src.items():
    coeff=list(map(int,(base/file).read_text().split()))
    assert all(0<=c<5 for c in coeff)
    v[name]=pack(coeff)
    out.append('def '+name+' : ℕ := '+literal(v[name])+'\n')
out+=["set_option maxHeartbeats 8000000 in",
      "theorem truncated_product : reduced ((wide q * wide s) % (1 <<< (24*185805))) = p := by decide +kernel",
      "","set_option maxHeartbeats 8000000 in",
      "theorem bezout : reduced (wide u * wide p + wide v * wide q) = 1 := by decide +kernel",
      "","end BandwidthFiveData"]
target=base/'BandwidthFiveData.lean'
target.write_text('\n'.join(out)+'\n')
print(target.stat().st_size,sha256(target.read_bytes()).hexdigest())
