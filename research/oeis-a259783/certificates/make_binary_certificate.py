from pathlib import Path
from functools import reduce
from operator import xor
import json
p = Path(__file__).resolve().parent
root = p.parent / "lean"
w = 10
period = 110
words = [0] * w + [1 << k for k in range(w)]
for t in range(2 * period + 2 * w):
    words.append(reduce(xor, (words[t+k] for k in range(2*w) if k != w), 0))
assert words[:period] == words[period:2*period]
bits = []
witness = []
inverses = []
for r in range(period):
    rows = words[r+w:r+2*w]
    left = [row | (1 << (w+i)) for i, row in enumerate(rows)]
    for i in range(w):
        pivot = next((j for j in range(i, w) if (left[j] >> i) & 1), None)
        if pivot is None: break
        left[i], left[pivot] = left[pivot], left[i]
        for j in range(w):
            if j != i and ((left[j] >> i) & 1):
                left[j] ^= left[i]
    invertible = all((row & 1023) == 1 << i for i, row in enumerate(left))
    bits.append(int(invertible))
    if invertible:
        inv = [row >> w for row in left]
        for i, mask in enumerate(inv):
            assert reduce(xor, (rows[k] for k in range(w) if (mask >> k) & 1), 0) == 1 << i
        inverses.extend(inv)
        witness.append(0)
    else:
        inverses.extend([0] * w)
        witness.append(next(y for y in range(1, 1 << w) if
                            all(bin(row & y).count('1') % 2 == 0 for row in rows)))
check = [int(s.split()[1]) for s in (p/'bandten-bfile.txt').read_text().splitlines() if s and not s.startswith('#')]
assert all(x%2 == bits[i%period] for i,x in enumerate(check))
def pack(x):return sum(a<<i for i,a in enumerate(x))
def div(x,y):
    q=0
    while x.bit_length()>=y.bit_length():
        k=x.bit_length()-y.bit_length()
        x ^= y<<k
        q |= 1<<k
    return q,x
numer=pack(bits); denom=(1<<period)|1
a,b=numer,denom
while b:a,b=b,div(a,b)[1]
num=div(numer,a)[0];den=div(denom,a)[0]
assert den.bit_length()-1==88
def array(name, entries):
    chunks=[', '.join(map(str, entries[i:i+14])) for i in range(0,len(entries),14)]
    return 'def '+name+' : Array ℕ := #[\n  '+',\n  '.join(chunks)+'\n]\n'
source='''import BandwidthParityMatrix

/-! # Exact binary boundary data for the width-ten band

Each row is a ten-bit linear form. The row recurrence and both kinds of rank
certificates below are checked in Lean. -/

namespace BandwidthParity
open Finset Matrix

def bit (a : ℕ) (j : Fin 10) : F := if a.testBit j.val then 1 else 0

'''+array('rows',words[:period])+'''
def form (t : ℕ) (j : Fin 10) : F := bit (rows[t%110]!) j

def value (y : Fin 10 → F) (t : ℕ) : F := ∑ j, form t j * y j

def boundaryMatrix (n : ℕ) : Matrix (Fin 10) (Fin 10) F :=
  fun i j => form (n+10+i.val) j

def isOddResidue (n : ℕ) := ('''+str(numer)+''':ℕ).testBit (n%110)

'''+array('inverseRows',inverses)+'\n'+array('nullSeeds',witness)+'''
def leftMatrix (r : Fin 110) : Matrix (Fin 10) (Fin 10) F :=
  fun i j => bit (inverseRows[10*r.val+i.val]!) j

def seed (r : Fin 110) : Fin 10 → F := bit (nullSeeds[r.val]!)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem table_rec : ∀ r : Fin 110, ∀ j : Fin 10,
    window (fun t => form t j) r.val = 0 := by decide +kernel

theorem first_rows : (∀ i j : Fin 10, form i.val j = 0) ∧
    ∀ i j : Fin 10, form (10+i.val) j = if i=j then 1 else 0 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem rank_full : ∀ r : Fin 110, isOddResidue r.val = true →
    leftMatrix r * boundaryMatrix r.val = 1 := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem rank_deficient : ∀ r : Fin 110, isOddResidue r.val = false →
    seed r ≠ 0 ∧ boundaryMatrix r.val *ᵥ seed r = 0 := by decide +kernel

end BandwidthParity
'''
(root/'BandwidthParityTable.lean').write_text(source)
(p/'binary-certificate.json').write_text(json.dumps({'period':period,'oneResidues':[i for i,v in enumerate(bits) if v],'numerator':num,'denominator':den,'hankelRank':88},indent=2)+'\n')
print('P',num, 'Q',den, 'odd residue classes',sum(bits))
