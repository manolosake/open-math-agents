import OMAReductions.R_oeis_a077402_R1
import Mathlib

/-! A column test for the unbounded tail of @gblacher2's ternary reverse-and-add
problem. In a step without an extra digit, a palindrome forces every raw column
sum below three. When the length grows, a palindrome must end in one. -/

namespace OMA.R_oeis_a077402_R1_H2_R1
open OMA.S_oeis_a077402

/-- Necessary digit tests for a palindrome after one step, for any starting value. -/
def H1 : Prop := ∀ n : ℕ, isPalBase3 (revAdd3 n) →
    let d := Nat.digits 3 n
    let e := Nat.digits 3 (revAdd3 n)
    (e.length = d.length → ∀ a ∈ List.zipWith (· + ·) d d.reverse, a < 3) ∧
    (e.length ≠ d.length → revAdd3 n % 3 = 1)

/-- In a length-preserving orbit step from time k ≥ 50 some raw column carries. -/
def H2 : Prop := ∀ k : ℕ, 50 ≤ k →
    let n := Nat.iterate revAdd3 k 103
    let d := Nat.digits 3 n
    (Nat.digits 3 (revAdd3 n)).length = d.length →
    ∃ a ∈ List.zipWith (· + ·) d d.reverse, 3 ≤ a

/-- In a growing step, only outputs whose units digit is one still need an
asymmetry witness. Both the units digit and the growth are directly computable. -/
def H3 : Prop := ∀ k : ℕ, 50 ≤ k →
    let n := Nat.iterate revAdd3 k 103
    (Nat.digits 3 (revAdd3 n)).length ≠ (Nat.digits 3 n).length →
    revAdd3 n % 3 = 1 → ¬ isPalBase3 (revAdd3 n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a077402_R1.H2 := by
  intro test carry grows k hk
  cases k with
  | zero => omega
  | succ k =>
    have h : 50 ≤ k := by omega
    rw [Function.iterate_succ_apply']
    intro pal
    let n := Nat.iterate revAdd3 k 103
    obtain ⟨fixed, changed⟩ := test n pal
    by_cases same : (Nat.digits 3 (revAdd3 n)).length = (Nat.digits 3 n).length
    · obtain ⟨a,ha,hlarge⟩ := carry k h same
      exact (fixed same a ha).not_ge hlarge
    · exact grows k h same (changed same) pal

end OMA.R_oeis_a077402_R1_H2_R1
