import BandwidthFiveWitness

namespace BandwidthRotating
open BandwidthFiveWitness BandwidthFiveParallel

/-- Byte masks sorted by Hamming weight of their coordinate. -/
def weights : Nat → List Nat
  | 0 => [255]
  | j+1 =>
    let r := weights j
    (r++[0]).zipWith (fun a b => a + (b <<< (8*(1 <<< j)))) (0::r)

def allowed : Nat := (weights 20)[10]!
def fieldOnes := markers 8 20
def byteNibble := 15*fieldOnes
def byteHigh := 128*fieldOnes

def oneMask (j : Nat) :=
  let space := 8*(1 <<< j)
  ((((1 <<< space)-1) <<< space) * markers (2*space) (19-j))

def takeAway (k x : Nat) :=
  x-k*(((x+((128-k)*fieldOnes)) &&& byteHigh) >>> 7)

def advance (x j : Nat) :=
  let z := (x &&& oneMask j) >>> (8*(1 <<< j))
  let opp := (j+10)%20
  let total := (List.range 20).foldl (fun v k =>
    if k=j ∨ k=opp then v else v+(z <<< (8*(1 <<< k)))) x
  let y := total &&& allowed
  let folded := (y &&& byteNibble)+((y >>> 4) &&& byteNibble)
  takeAway 5 (takeAway 10 folded)

def boundary (j : Nat) := ((1023 <<< j) % 1048576) + (1023 >>> (20-j))
def initial := 1 <<< (8*1023)
def observation (x j : Nat) := (x >>> (8*boundary j)) % 256

def trace : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n+1, t, x, acc =>
    let j := t%20
    trace n (t+1) (advance x j) (acc + (observation x j <<< (24*t)))

end BandwidthRotating
