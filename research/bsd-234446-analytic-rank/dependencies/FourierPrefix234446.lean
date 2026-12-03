-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
# Exact arithmetic for the first 900 Euler coefficients of 234446.a1

The point count at an odd good prime uses the discriminant of the equation
as a quadratic in its second coordinate. A mask records the quadratic
residues, so the character is computed by exact modular arithmetic. The prime-power recurrence and
multiplicativity then evaluate the coefficient table used by the fourth
Mellin moment certificate. The bad local polynomials of this model are
`1 + X` at 2 and `1 - X` at 117223.
-/

open scoped BigOperators

namespace LeftToSolve.BSD.FourierPrefix234446

def fiberDiscriminant (x : ℤ) : ℤ :=
  x * (x * (4 * x - 3) - 316) + 1156

private def squareMask (p : ℕ) : ℕ :=
  (List.range p).foldl (fun acc x ↦ acc ||| (1 <<< (x * x % p))) 0

private theorem testBit_foldl_squareMask (p j a : ℕ) (xs : List ℕ) :
    ((xs.foldl (fun acc x ↦ acc ||| (1 <<< (x * x % p))) a).testBit j = true) ↔
      a.testBit j = true ∨ ∃ x ∈ xs, x * x % p = j := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq, List.exists_mem_cons_iff]
    tauto

private theorem testBit_squareMask (p j : ℕ) : (squareMask p).testBit j = true ↔
    ∃ x < p, x * x % p = j := by
  unfold squareMask
  simp [testBit_foldl_squareMask]

private def characterWithMask (p mask : ℕ) (a : ℤ) : ℤ :=
  let r := (a % (p : ℤ)).toNat
  if r = 0 then 0 else if mask.testBit r then 1 else -1

private theorem characterWithMask_eq_legendre (p : ℕ) [Fact p.Prime] (a : ℤ) :
    characterWithMask p (squareMask p) a = legendreSym p a := by
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hV : (a : ZMod p).val = (a % (p : ℤ)).toNat :=
    congrArg Int.toNat (ZMod.val_intCast (n := p) a)
  have hR : (((a % (p : ℤ)).toNat : ℕ) : ZMod p) = (a : ZMod p) := by
    rw [← hV, ZMod.natCast_val, ZMod.cast_id]
  have h0 : (a % (p : ℤ)).toNat = 0 ↔ (a : ZMod p) = 0 := by
    rw [← hV, ZMod.val_eq_zero]
  have hSquare : (squareMask p).testBit (a % (p : ℤ)).toNat = true ↔ IsSquare (a : ZMod p) := by
    rw [testBit_squareMask]
    constructor
    · rintro ⟨x, _, he⟩
      refine ⟨(x : ZMod p), ?_⟩
      rw [← hR, ← he, ZMod.natCast_mod, Nat.cast_mul]
    · rintro ⟨x, hx⟩
      refine ⟨x.val, ZMod.val_lt _, ?_⟩
      have h := congrArg ZMod.val hx
      rwa [hV, ZMod.val_mul, eq_comm] at h
  simp only [characterWithMask, h0]
  split_ifs with ha hs
  · exact ((legendreSym.eq_zero_iff p a).mpr ha).symm
  · exact ((legendreSym.eq_one_iff p ha).mpr (hSquare.mp hs)).symm
  · exact ((legendreSym.eq_neg_one_iff p).mpr (fun h ↦ hs (hSquare.mpr h))).symm

private theorem foldl_add_map (f : ℕ → ℤ) (xs : List ℕ) (a : ℤ) :
    xs.foldl (fun acc x ↦ acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

private theorem sum_range_map_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]


def goodPrimeTrace (p : ℕ) : ℤ :=
  let mask := squareMask p
  Neg.neg ((List.range p).foldl (fun (acc : ℤ) (x : ℕ) ↦
    acc + characterWithMask p mask (fiberDiscriminant x)) 0)

theorem goodPrimeTrace_eq_character_sum (p : ℕ) [Fact p.Prime] :
    goodPrimeTrace p = -∑ x : ZMod p, quadraticChar (ZMod p)
      (x * (x * (4 * x - 3) - 316) + 1156) := by
  let : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  simp only [goodPrimeTrace, foldl_add_map, zero_add, sum_range_map_eq_sum_range]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro x
  have hVal : (ZMod.finEquiv p x).val = x.val := by
    cases p with
    | zero => exact (Fin.elim0 x)
    | succ n => rfl
  have hx : (x.val : ZMod p) = ZMod.finEquiv p x := by
    rw [← hVal, ZMod.natCast_val, ZMod.cast_id]
  rw [characterWithMask_eq_legendre p, legendreSym]
  simp only [fiberDiscriminant]
  push_cast
  rw [hx]
  rfl

def primeTrace (p : ℕ) : ℤ :=
  if p = 2 then -1 else if p = 117223 then 1 else goodPrimeTrace p

def primePowerCoefficient (a q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a
  | n + 2 => a * primePowerCoefficient a q (n + 1) - q * primePowerCoefficient a q n

open PowerSeries in
/-- The recurrence gives the coefficients of the inverse local polynomial. -/
theorem primePowerCoefficient_inv (a q : ℤ) :
    invOfUnit (1 - C a * X + C q * X ^ 2) 1 = mk (primePowerCoefficient a q) := by
  let P : PowerSeries ℤ := 1 - C a * X + C q * X ^ 2
  let S : PowerSeries ℤ := mk (primePowerCoefficient a q)
  have hConst : constantCoeff P = (1 : ℤˣ) := by simp [P]
  have hMul : P * S = 1 := by
    ext n
    have hExpand : P * S = S - C a * (X ^ (1 : ℕ) * S) + C q * (X ^ 2 * S) := by
      simp [P, add_mul, sub_mul, mul_assoc]
    rw [hExpand]
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one, S, coeff_mk]
    cases n with
    | zero => simp [primePowerCoefficient]
    | succ n =>
      cases n with
      | zero => simp [primePowerCoefficient]
      | succ n =>
        rw [if_pos (by omega : 1 ≤ n.succ.succ), if_pos (by omega : 2 ≤ n.succ.succ),
          if_neg (by omega : n.succ.succ ≠ 0), show n.succ.succ - 1 = n + 1 by omega,
          show n.succ.succ - 2 = n by omega]
        change primePowerCoefficient a q (n + 2) - a * primePowerCoefficient a q (n + 1) +
          q * primePowerCoefficient a q n = 0
        rw [primePowerCoefficient]
        ring
  change invOfUnit P 1 = S
  calc
    _ = invOfUnit P 1 * (P * S) := by rw [hMul, mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul P 1 hConst, one_mul]

def primePowerForCurve (p k : ℕ) : ℤ :=
  primePowerCoefficient (primeTrace p) (if p = 2 ∨ p = 117223 then 0 else (p : ℤ)) k

def coefficient (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, primePowerForCurve p (n.factorization p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The coefficient table of the fourth Mellin moment certificate. -/
def stored : Array ℤ :=
  #[0, 1, -1, -3, 1, -4, 3, -5, -1, 6, 4, -6, -3, -6, 5, 12,
   1, -6, -6, -8, -4, 15, 6, -6, 3, 11, 6, -9, -5, -6, -12, -4,
   -1, 18, 6, 20, 6, -11, 8, 18, 4, -9, -15, -4, -6, -24, 6, -8,
   -3, 18, -11, 18, -6, -10, 9, 24, 5, 24, 6, 0, 12, -7, 4, -30,
   1, 24, -18, -7, -6, 18, -20, -13, -6, -8, 11, -33, -8, 30, -18, 10,
   -4, 9, 9, -3, 15, 24, 4, 18, 6, -6, 24, 30, -6, 12, 8, 32,
   3, 7, -18, -36, 11, 0, -18, -1, 6, -60, 10, 2, -9, -14, -24, 33,
   -5, -6, -24, 24, -6, -36, 0, 30, -12, 25, 7, 27, -4, -24, 30, -15,
   -1, 12, -24, -19, 18, 40, 7, 36, 6, -2, -18, 12, 20, 24, 13, 36,
   6, 24, 8, -54, -11, -2, 33, 16, 8, -36, -30, 16, 18, 9, -10, 30,
   4, 30, -9, -20, -9, -72, 3, 14, -15, 23, -24, -48, -4, 2, -18, -55,
   -6, 0, 6, -20, -24, -26, -30, 21, 6, 44, -12, 36, -8, 45, -32, -12,
   -3, 5, -7, -72, 18, -12, 36, -20, -11, 21, 0, 30, 18, 36, 1, -36,
   -6, 48, 60, -2, -10, 39, -2, 16, 9, 20, 14, 24, 24, 36, -33, 7,
   5, 66, 6, 10, 24, 7, -24, -90, 6, -10, 36, 32, 0, -30, -30, -15,
   12, 11, -25, 0, -7, -72, -27, 48, 4, 9, 24, 6, -30, 36, 15, -72,
   1, 17, -12, 55, 24, -36, 19, -24, -18, 40, -40, 18, -7, -17, -36, -23,
   -6, -90, 2, -66, 18, -15, -12, -24, -20, -16, -24, 9, -13, -96, -36, 45,
   -6, 19, -24, -21, -8, 24, 54, 0, 11, 54, 2, 36, -33, 20, -16, 0,
   -8, 28, 36, -12, 30, 3, -16, -32, -18, 5, -9, 120, 10, 27, -30, 36,
   -4, -6, -30, 48, 9, -66, 20, 42, 9, 40, 72, 1, -3, -66, -14, 28,
   15, 0, -23, 18, 24, 24, 48, -55, 4, -72, -2, -23, 18, -5, 55, 54,
   6, 2, 0, 52, -6, -90, 20, -4, 24, 45, 26, -75, 30, 32, -21, -26,
   -6, -54, -44, 50, 12, -31, -36, 72, 8, 36, -45, -10, 32, 45, 12, -1,
   3, -120, -5, -24, 7, -4, 72, 36, -18, 57, 12, -40, -36, -27, 20, -120,
   11, 10, -21, 24, 0, -36, -30, 66, -18, 25, -36, 6, -1, 0, 36, 12,
   6, -36, -48, 6, -60, -32, 2, -48, 10, -66, -39, 35, 2, -108, -16, 10,
   -9, -10, -20, -72, -14, 48, -24, 23, -24, 108, -36, -11, 33, 24, -7, 6,
   -5, -6, -66, 54, -6, -48, -10, -120, -24, 24, -7, 54, 24, -6, 90, -40,
   -6, -48, 10, -24, -36, 35, -32, -27, 0, 24, 30, -88, 30, -60, 15, -4,
   -12, 66, -11, -90, 25, -28, 0, -4, 7, 60, 72, 40, 27, 36, -48, 144,
   -4, 65, -9, -7, -24, -42, -6, 32, 30, 0, -36, -69, -15, -21, 72, 40,
   -1, 72, -17, 4, 12, 48, -55, -6, -24, 5, 36, -21, -19, 165, 24, 24,
   18, 13, -40, 0, 40, 54, -18, -8, 7, 60, 17, -108, 36, -5, 23, 78,
   6, 56, 90, -20, -2, -42, 66, 48, -18, -50, 15, -132, 12, -30, 24, 24,
   20, -108, 16, -21, 24, 24, -9, -45, 13, 1, 96, 10, 36, 36, -45, -66,
   6, -18, -19, -15, 24, 15, 21, 60, 8, 144, -24, -18, -54, 32, 0, 36,
   -11, -19, -54, -120, -2, 60, -36, -10, 33, 44, -20, -42, 16, -100, 0, 45,
   8, -90, -28, 48, -36, -10, 12, -108, -30, 41, -3, 44, 16, 54, 32, 30,
   18, 41, -5, -144, 9, 66, -120, -14, -10, 6, -27, 60, 30, -108, -36, -78,
   4, 25, 6, -10, 30, -48, -48, 9, -9, 0, 66, -60, -20, 36, -42, 76,
   -9, -48, -40, -2, -72, -15, -1, -108, 3, -160, 66, 36, 14, -21, -28, 42,
   -15, -27, 0, -99, 23, -24, -18, -35, -24, -30, -24, -46, -48, 8, 55, -21,
   -4, 60, 72, -22, 2, 180, 23, -48, -18, 54, 5, 30, -55, 6, -54, 88,
   -6, -96, -2, 0, 0, -14, -52, 60, 6, 24, 90, -144, -20, 45, 4, -21,
   -24, 5, -45, -33, -26, -66, 75, -26, -30, -27, -32, 24, 21, 17, 26, 216,
   6, 42, 54, 34, 44, -144, -50, -26, -12, 8, 31, -18, 36, -10, -72, 32,
   -8, -18, -36, -64, 45, -10, 10, -108, -32, -7, -45, 70, -12, 144, 1, 0,
   -3, -2, 120, -51, 5, -8, 24, -44, -7, -165, 4, 72, -72, 78, -36, 54,
   18, -36, -57, -18, -12, 72, 40, 30, 36, 42, 27, -120, -20, -49, 120, 48,
   -11, -36, -10, 48, 21, -120, -24, 51, 0, -30, 36, -20, 30, 69, -66, 80,
   18, 32, -25, 180, 36, -35, -6, 4, 1, 198, 0, -15, -36, 51, -12, 45,
   -6, -108, 36, -56, 48, 36, -6, -16, 60, 7, 32, 48, -2, -92, 48, -125,
   -10, -27, 66, 66, 39, -28, -35, 192, -2, -42, 108, 41, 16, -135, -10, 25,
   9, -8, 10, -57, 20, -60, 72, 42, 14, 42, -48, 120, 24, 12, -23, -72,
   24, 19, -108, -4, 36, 0, 11, -1, -33, 75, -24, -54, 7, 64, -6, 80,
   5, -108, 6, 24, 66
  ]

private def tracePasses (p : ℕ) : Bool :=
  if p.Prime then decide (primeTrace p = stored[p]?.getD 0) else true

private def traceChunk (i : ℕ) : Bool :=
  (List.range' (25 * i) (min 25 (901 - 25 * i))).all tracePasses

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk00 : traceChunk 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk01 : traceChunk 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk02 : traceChunk 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk03 : traceChunk 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk04 : traceChunk 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk05 : traceChunk 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk06 : traceChunk 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk07 : traceChunk 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk08 : traceChunk 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk09 : traceChunk 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk10 : traceChunk 10 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk11 : traceChunk 11 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk12 : traceChunk 12 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk13 : traceChunk 13 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk14 : traceChunk 14 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk15 : traceChunk 15 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk16 : traceChunk 16 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk17 : traceChunk 17 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk18 : traceChunk 18 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk19 : traceChunk 19 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk20 : traceChunk 20 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk21 : traceChunk 21 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk22 : traceChunk 22 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk23 : traceChunk 23 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk24 : traceChunk 24 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk25 : traceChunk 25 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk26 : traceChunk 26 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk27 : traceChunk 27 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk28 : traceChunk 28 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk29 : traceChunk 29 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk30 : traceChunk 30 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk31 : traceChunk 31 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk32 : traceChunk 32 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk33 : traceChunk 33 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk34 : traceChunk 34 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk35 : traceChunk 35 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem traceChunk36 : traceChunk 36 = true := by decide +kernel

private theorem traceChunk_passes (i : ℕ) (hi : i < 37) : traceChunk i = true := by
  interval_cases i
  · exact traceChunk00
  · exact traceChunk01
  · exact traceChunk02
  · exact traceChunk03
  · exact traceChunk04
  · exact traceChunk05
  · exact traceChunk06
  · exact traceChunk07
  · exact traceChunk08
  · exact traceChunk09
  · exact traceChunk10
  · exact traceChunk11
  · exact traceChunk12
  · exact traceChunk13
  · exact traceChunk14
  · exact traceChunk15
  · exact traceChunk16
  · exact traceChunk17
  · exact traceChunk18
  · exact traceChunk19
  · exact traceChunk20
  · exact traceChunk21
  · exact traceChunk22
  · exact traceChunk23
  · exact traceChunk24
  · exact traceChunk25
  · exact traceChunk26
  · exact traceChunk27
  · exact traceChunk28
  · exact traceChunk29
  · exact traceChunk30
  · exact traceChunk31
  · exact traceChunk32
  · exact traceChunk33
  · exact traceChunk34
  · exact traceChunk35
  · exact traceChunk36

/-- Recompute the recorded prime traces by exact finite field arithmetic. -/
theorem primeTrace_eq_stored (p : ℕ) (hp : p.Prime) (hBound : p < 901) :
    primeTrace p = stored[p]?.getD 0 := by
  let i := p / 25
  have hi : i < 37 := by dsimp [i]; omega
  have hMem : p ∈ List.range' (25 * i) (min 25 (901 - 25 * i)) := by
    refine List.mem_range'.2 ⟨p % 25, ?_, ?_⟩ <;> dsimp [i] <;> omega
  have h := List.all_eq_true.mp (traceChunk_passes i hi) p hMem
  simpa [tracePasses, hp] using h

private def coefficientUsingTable (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    primePowerCoefficient (stored[p]?.getD 0) (if p = 2 ∨ p = 117223 then 0 else (p : ℤ))
      (n.factorization p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem tableRecurrence :
    ((List.range 901).map coefficientUsingTable).toArray = stored := by
  decide +kernel

/-- Exact agreement of the geometric trace model and the recorded coefficients. -/
theorem coefficient_eq_stored (n : ℕ) (hn : n < 901) : coefficient n = stored[n]?.getD 0 := by
  have h := congrArg (fun a : Array ℤ ↦ a[n]?.getD 0) tableRecurrence
  have hTable : coefficientUsingTable n = stored[n]?.getD 0 := by
    simpa only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hn,
      Option.map_some, Option.getD_some] using h
  rw [← hTable]
  unfold coefficient coefficientUsingTable
  by_cases h0 : n = 0
  · simp [h0]
  · rw [if_neg h0, if_neg h0]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpBound := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hn
    rw [primePowerForCurve, primeTrace_eq_stored p hp' hpBound]

/-- The finite local-factor calculation transfers to any multiplicative
Dirichlet series with the stated prime-power coefficients. -/
theorem multiplicative_eq_stored (f : ArithmeticFunction ℤ) (hf : f.IsMultiplicative)
    (hEuler : ∀ p : ℕ, p.Prime → p < 901 → ∀ k : ℕ, f (p ^ k) = primePowerForCurve p k)
    (n : ℕ) (hn : n < 901) : f n = stored[n]?.getD 0 := by
  rw [← coefficient_eq_stored n hn, coefficient]
  by_cases h0 : n = 0
  · simp [h0]
  · rw [if_neg h0, ArithmeticFunction.IsMultiplicative.multiplicative_factorization f hf h0]
    change (∏ p ∈ n.primeFactors, f (p ^ n.factorization p)) = _
    apply Finset.prod_congr rfl
    intro p hp
    exact hEuler p (Nat.prime_of_mem_primeFactors hp)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hn) _

end LeftToSolve.BSD.FourierPrefix234446

#print axioms LeftToSolve.BSD.FourierPrefix234446.goodPrimeTrace_eq_character_sum
#print axioms LeftToSolve.BSD.FourierPrefix234446.primePowerCoefficient_inv
#print axioms LeftToSolve.BSD.FourierPrefix234446.multiplicative_eq_stored
