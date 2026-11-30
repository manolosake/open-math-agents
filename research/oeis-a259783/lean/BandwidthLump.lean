import Mathlib

namespace BandwidthLump
open Finset Matrix

/-- Sum the multiplicities of all transitions entering a class. -/
noncomputable def fiberSum {S U : Type*} [Fintype S] [DecidableEq U]
    (π : S → U) (M : Matrix S S ℚ) (i : S) (u : U) : ℚ :=
  ∑ x, if π x=u then M i x else 0

noncomputable def quotient {S U : Type*} [Fintype S] [DecidableEq U]
    (π : S → U) (repr : U → S) (M : Matrix S S ℚ) : Matrix U U ℚ :=
  fun i j => fiberSum π M (repr i) j

private lemma sum_group {S U : Type*} [Fintype S] [Fintype U] [DecidableEq U]
    (π : S → U) (M : Matrix S S ℚ) (i : S) (f : U → ℚ) :
    (∑ u, fiberSum π M i u*f u) = ∑ x, M i x*f (π x) := by
  unfold fiberSum
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

/-- A singleton final class lets the quotient recover the individual matrix entry
for every path length. -/
theorem entry {S U : Type*} [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
    (π : S → U) (repr : U → S) (M : Matrix S S ℚ)
    (consistent : ∀ i u, fiberSum π M i u=fiberSum π M (repr (π i)) u)
    (e : S) (singleton : ∀ x, π x=π e → x=e) :
    ∀ n i, (M^n) i e = ((quotient π repr M)^n) (π i) (π e) := by
  intro n
  induction n with
  | zero =>
    intro i
    simp only [pow_zero,Matrix.one_apply]
    by_cases h : i=e
    · simp [h]
    · have hq : π i ≠ π e := fun h' => h (singleton i h')
      simp [h,hq]
  | succ n ih =>
    intro i
    rw [pow_succ',pow_succ',mul_apply,mul_apply]
    simp_rw [ih]
    unfold quotient
    change _ = ∑ u, fiberSum π M (repr (π i)) u*_
    simp_rw [←consistent i]
    exact (sum_group π M i (fun u => ((quotient π repr M)^n) u (π e))).symm

lemma flip_fiber {S U : Type*} [Fintype S] [DecidableEq U] (π : S → U)
    (M : Matrix S S ℚ) (flip : S ≃ S) (keep : ∀ x, π (flip x)=π x)
    (sym : ∀ i j, M (flip i) (flip j)=M i j) (i : S) (u : U) :
    fiberSum π M (flip i) u=fiberSum π M i u := by
  unfold fiberSum
  rw [←Equiv.sum_comp flip (fun x => if π x=u then M (flip i) x else 0)]
  simp only [keep,sym]

end BandwidthLump
