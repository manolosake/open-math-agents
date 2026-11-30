import BandwidthFiveRead

namespace BandwidthFiveParallel
open BandwidthFiveData

/-- A repeated field marker, with a one in position zero of each field. -/
def markers (stride : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => let r := markers stride j; r + (r <<< (stride*(1 <<< j)))

def lowMask (j : Nat) :=
  let m := 1 <<< j
  ((1 <<< (3*m))-1) * markers (48*m) (17-j)

def spreadStep (j x : Nat) :=
  let m := 1 <<< j
  let lo := lowMask j
  (x &&& lo) + ((x &&& (lo <<< (3*m))) <<< (21*m))

def gatherStep (j x : Nat) :=
  let m := 1 <<< j
  let lo := lowMask j
  (x &&& lo) + ((x >>> (21*m)) &&& (lo <<< (3*m)))

def widen (x : Nat) := (List.range 18).reverse.foldl (fun a j => spreadStep j a) x
def gather (x : Nat) := (List.range 18).foldl (fun a j => gatherStep j a) x
def ones := markers 24 18

def smallSubtract (threshold x : Nat) :=
  x - threshold * (((x + ((128-threshold)*ones)) &&& (128*ones)) >>> 7)

def narrow (z : Nat) :=
  let nib := 15*ones
  let a := (z &&& nib) + ((z >>> 4) &&& nib) + ((z >>> 8) &&& nib)
    + ((z >>> 12) &&& nib) + ((z >>> 16) &&& nib) + ((z >>> 20) &&& nib)
  let b := (a &&& nib) + ((a >>> 4) &&& nib)
  gather (smallSubtract 5 (smallSubtract 10 (smallSubtract 20 b)))

set_option maxHeartbeats 8000000 in
theorem truncated_product : narrow ((widen q * widen s) % (1 <<< (24*185805))) = p := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem bezout : narrow (widen u * widen p + widen v * widen q) = 1 := by decide +kernel

end BandwidthFiveParallel
