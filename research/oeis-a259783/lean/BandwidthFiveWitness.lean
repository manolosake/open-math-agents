import BandwidthFiveParallel

namespace BandwidthFiveWitness
open BandwidthFiveData BandwidthFiveParallel

def b : Nat := 1 <<< 24
def len : Nat := 185805
def bound (n : Nat) := 1 <<< (24*n)
def mask (c : Nat) := c*((bound len-1)/(b-1))
def sn := widen s
def pn := widen p
def qn := widen q
def un := widen u
def vn := widen v
def low := (sn*qn) % bound len
def prodQuot := (low-pn)/5
def full := un*pn+vn*qn
def bezQuot := (full-1)/5

set_option maxHeartbeats 9000000 in
theorem lengths : sn < bound len ∧ pn < bound 92871 ∧ qn < bound 92891 ∧
    un < bound 92890 ∧ vn < bound 92870 ∧ prodQuot < bound len ∧ bezQuot < bound len ∧
    (qn >>> (24*92890)) % b = 1 := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem small : sn &&& mask 7 = sn ∧ pn &&& mask 7 = pn ∧ qn &&& mask 7 = qn ∧
    un &&& mask 7 = un ∧ vn &&& mask 7 = vn := by decide +kernel

set_option maxHeartbeats 9000000 in
theorem quotients : prodQuot &&& mask 1048575 = prodQuot ∧ bezQuot &&& mask 1048575 = bezQuot ∧
    low = 5*prodQuot+pn ∧ full = 5*bezQuot+1 := by decide +kernel

#print axioms lengths
#print axioms small
#print axioms quotients
end BandwidthFiveWitness
