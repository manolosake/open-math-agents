import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Algebraic certificates for collective optical distillation. The operator
    normal forms, LOCC constructions and limit arguments are in the manuscript. -/
open scoped BigOperators
namespace OpticalCapacity.CollectiveOpticalDistillation

theorem local_fidelity_loss (L v : ℝ) (hL : 0 < L) (hv : 0 ≤ v) :
    1-(1+L*(1+v))/(L*(L+1+v)) = (L^2-1)/(L*(L+1+v)) := by
  field_simp [ne_of_gt hL, show L+1+v ≠ 0 by linarith]
  ring

theorem grouped_probability (K b L v : ℝ) :
    (L+1+v)*(K-1)*(K+b) =
      (K-1)*v*(K+b) + (L+1)*((K-1)*(K+b+b*v)-b*(K-1)*v) := by
  ring

theorem group_filter_product (j v : ℝ) (hj : 1 ≤ j) (hv : 0 ≤ v) :
    (2+j*(1+v)) * ((5*j+1+(3*j-1)*v)/(2*j*(2+j*(1+v)))) =
       (5+3*v+(1-v)/j)/2 := by
  have hpos : 0 < 2+j*(1+v) := by nlinarith [mul_nonneg (by linarith : 0 ≤ j) hv]
  field_simp [show j ≠ 0 by linarith, ne_of_gt hpos]
  ring

theorem group_weight_lower (j v : ℝ) (hj : 1 ≤ j) (hv : 0 ≤ v) :
    2*(1+v) ≤ 5+3*v+(1-v)/j := by
  have hjp : 0 < j := by linarith
  have h : -(3+v) ≤ (1-v)/j := by
    apply (le_div_iff₀ hjp).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) hv]
  linarith

theorem group_excess_lower (j v : ℝ) (hj : 1 ≤ j) (hv : 0 ≤ v) :
    v/(5+3*v) ≤ (j+1)*v/(5*j+1+(3*j-1)*v) := by
  have hden : 0 < 5*j+1+(3*j-1)*v :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (by linarith) hv)
  apply (div_le_div_iff₀ (by linarith : 0 < 5+3*v) hden).2
  nlinarith only [hv, sq_nonneg v]

theorem finite_decoder_probability {ι : Type*} (G : Finset ι)
    (joint weight : ι → ℝ) (factor r : ℝ)
    (hfactor : 0 ≤ factor) (hmass : r ≤ ∑ j ∈ G, weight j)
    (hbranch : ∀ j ∈ G, factor * weight j ≤ joint j) :
    factor*r ≤ ∑ j ∈ G, joint j := by
  calc
    factor*r ≤ factor * ∑ j ∈ G, weight j := mul_le_mul_of_nonneg_left hmass hfactor
    _ = ∑ j ∈ G, factor * weight j := Finset.mul_sum ..
    _ ≤ ∑ j ∈ G, joint j := Finset.sum_le_sum hbranch

theorem binary_comparison (K b lam : ℝ) (hK : 1 < K) (hb : 0 < b)
    (hh : lam ≤ 1) :
    let den := K*(1-lam)+b
    let e := (K-1)*lam/den
    let R := (K+b-1)/b
    e^2/(R-1) ≤ (1+e)*e*lam/R := by
  dsimp
  have hd : 0 < K*(1-lam)+b :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (sub_nonneg.mpr hh)) hb
  have hn : 0 < K+b-1 := by linarith
  have hfac : 0 ≤ (K-1)*b*lam^2*(1-lam) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hb.le) (sq_nonneg lam)) (sub_nonneg.mpr hh)
  rw [show (K+b-1)/b-1 = (K-1)/b by
    field_simp [ne_of_gt hb]
    ring]
  apply sub_nonneg.mp
  convert div_nonneg hfac (mul_nonneg (sq_nonneg (K*(1-lam)+b)) hn.le) using 1
  field_simp [ne_of_gt hb, ne_of_gt hd, ne_of_gt hn, ne_of_gt (sub_pos.mpr hK)]
  ring

theorem limiting_constants :
    (1/2 : ℚ)*(1/4)*(1/2+3*(1/2)/2) = 5/32 ∧
    (1+(2 : ℚ)/5)/2 = 7/10 ∧
    ((3/4 : ℚ)^2-(1/2)^2)/2 = 5/32 ∧
    2*((1/3 : ℚ)+2*(1/6)^2) = 7/9 := by norm_num

theorem likelihood_moment_algebra (a : ℝ) :
    (a-1)+(a-1)^2/2 = (a^2-1)/2 := by ring

theorem coherent_information_ratio (K b : ℝ) (hne : K+b-1 ≠ 0) :
    K - b/(K+b-1) = (K+b)*(1-b/(K+b-1)) := by
  field_simp [hne]
  ring

theorem tilted_exponent (A r : ℝ) (hr : r ≠ 0) :
    A*r/2 + (A*r^2/2)/r - A*r^2/2 = A*r-A*r^2/2 := by
  field_simp [hr]
  ring

#print axioms local_fidelity_loss
#print axioms grouped_probability
#print axioms group_filter_product
#print axioms group_weight_lower
#print axioms group_excess_lower
#print axioms finite_decoder_probability
#print axioms binary_comparison
#print axioms limiting_constants
#print axioms likelihood_moment_algebra
#print axioms coherent_information_ratio
#print axioms tilted_exponent
end OpticalCapacity.CollectiveOpticalDistillation
