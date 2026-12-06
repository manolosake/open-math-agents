import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace OpticalCapacity.BellError

open scoped BigOperators

/-- The summands are the absolute values of the weighted two-column minors.
This bound is uniform in the size of the Fock truncation. -/
theorem weighted_minor_bound {ι : Type*} (s : Finset ι)
    (u v weight : ι → ℝ) (cap : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : ∀ i ∈ s, 0 ≤ v i)
    (hw : ∀ i ∈ s, 0 ≤ weight i ∧ weight i ≤ cap) :
    (∑ i ∈ s, weight i * (u i * v i)) ^ 2 ≤
      cap ^ 2 * ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2)) := by
  have hn : 0 ≤ ∑ i ∈ s, weight i * (u i * v i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).1 (mul_nonneg (hu i hi) (hv i hi))
  have hc : (∑ i ∈ s, weight i * (u i * v i)) ≤ cap * ∑ i ∈ s, u i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hw i hi).2 (mul_nonneg (hu i hi) (hv i hi))
  calc
    _ ≤ (cap * ∑ i ∈ s, u i * v i) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self hn hc
    _ = cap ^ 2 * (∑ i ∈ s, u i * v i) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq s u v) (sq_nonneg cap)

/-- Bounding loss on a joint measurement outcome does not assume the slots are independent.
Integrating this pointwise statement in the common measurement distribution gives the union bound. -/
theorem joint_failure {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1-p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrest : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1 :=
      fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, p i) ≤ 1 :=
      Finset.prod_le_one (fun i hi => (hrest i hi).1) (fun i hi => (hrest i hi).2)
    have hnon := mul_nonneg (sub_nonneg.mpr (hu a (Finset.mem_insert_self a s)).2)
      (sub_nonneg.mpr hprod)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    nlinarith [ih hrest]

/-- After weighting the vacuum, this identity gives the nonnegative square
which fixes the leading coefficient of the optical upper bound. -/
theorem compare_square (a u v : ℝ) (ha : a ≠ 0) :
    u ^ 2/a + a*v ^ 2 - 2*u*v = (u-a*v)^2/a := by
  field_simp
  ring

/-- The exact optical parameters in the two noise comparisons. -/
theorem noise_identities (x : ℝ) (h : 1+x ≠ 0) :
    1 - (1-x)/(1+x) = 2*x/(1+x) ∧
    2*x-2*x/(1+x) = x*(2*x/(1+x)) := by
  constructor <;> field_simp <;> ring

#print axioms weighted_minor_bound
/-- Isotropic bilateral recurrence gains a factor 6/5 up to excess 1/4. -/
theorem recurrence_gain (x : ℝ) (hx : 0 ≤ x) (hquarter : x ≤ 1/4) :
    (6/5 : ℝ) ≤ 3*(2+x)/(5+2*x+2*x^2) := by
  have hd : 0 < 5+2*x+2*x^2 := by positivity
  apply (le_div_iff₀ hd).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hquarter)]

#print axioms recurrence_gain
#print axioms joint_failure
#print axioms compare_square
#print axioms noise_identities

end OpticalCapacity.BellError
