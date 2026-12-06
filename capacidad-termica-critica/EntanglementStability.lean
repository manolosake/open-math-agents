import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OpticalCapacity.EntanglementStability

theorem finite_effect_comparison {ι : Type*} (s : Finset ι) (w l m : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∀ i ∈ s, 0 ≤ m i ∧ m i ≤ 1) :
    (∑ i ∈ s, w i * l i * m i) ^ 2 ≤
      (∑ i ∈ s, w i * (l i)^2) * ∑ i ∈ s, w i * m i := by
  have hf : ∀ i ∈ s, 0 ≤ w i * (l i)^2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hg : ∀ i ∈ s, 0 ≤ w i * (m i)^2 :=
    fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsq : ∀ i ∈ s, (w i * l i * m i)^2 =
      (w i * (l i)^2) * (w i * (m i)^2) := by
    intro i _
    ring
  apply (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hf hg hsq).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg hf)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  nlinarith [mul_nonneg (hm i hi).1 (sub_nonneg.mpr (hm i hi).2)]

theorem test_envelope (a b c t : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : 0 < t) (h : a^2 ≤ c*b) : a-t*b ≤ c/(4*t) := by
  apply (le_div_iff₀ (by linarith : 0 < 4*t)).2
  rcases hb.eq_or_lt with hz | hpos
  · rw [← hz] at h ⊢
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    simpa [ha] using hc
  · have hmul : ((a - t*b)*(4*t))*b ≤ c*b := by
      nlinarith [sq_nonneg (a-2*t*b)]
    exact le_of_mul_le_mul_right hmul hpos

theorem gaussian_second_moment_denominator (δ : ℝ) (h : δ < 1) :
    (1-δ)^2 * (2/(1-δ)-1) = 1-δ^2 := by
  have hne : 1-δ ≠ 0 := ne_of_gt (sub_pos.mpr h)
  field_simp
  ring

theorem simulated_margin (eta v : ℝ) (h : 0 < eta) :
    ((1+2*eta)*v/3)/(2+1/eta) = eta*v/3 := by
  have hd : 2*eta+1 ≠ 0 := by linarith
  have he : eta ≠ 0 := ne_of_gt h
  field_simp
  ring

theorem maximum_pair_count (eta : ℝ) (h : eta ≤ 1) :
    eta*(2-eta)^2/27 ≤ 32/729 := by
  have hpos : 0 ≤ 8/3-eta := by linarith
  nlinarith [mul_nonneg (sq_nonneg (eta-2/3)) hpos]

theorem half_transmission_pair_count : (1/2 : ℝ)*(2-1/2)^2/27 = 1/24 := by
  norm_num

theorem group_excess_le_input (m u : ℝ) (hm : 2 ≤ m) (hu : 0 ≤ u) :
    (m-1)*u/(m+1+u) ≤ u := by
  apply (div_le_iff₀ (by linarith : 0 < m+1+u)).2
  nlinarith [sq_nonneg u]

theorem embedded_fidelity (m u : ℝ) (hm : 2 ≤ m) (hu : 0 ≤ u) :
    (1+(m-1)*u/(m+1+u))/m = (1+m*(1+u))/(m*(m+1+u)) := by
  have hm0 : m ≠ 0 := by linarith
  have hs : m+1+u ≠ 0 := by linarith
  field_simp
  ring

theorem leading_coefficient_ratio (m eta : ℝ) (hm : 2 ≤ m) (he : eta ≤ 1) :
    m*(m+1)*(2-eta)/(3*(m-1)*(m+2)) ≤ 1-eta/2 := by
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < m+2 := by linarith
  have h3 : 0 ≤ m-2 := by linarith
  have h4 : 0 < m+3 := by linarith
  have h5 : 0 < 2-eta := by linarith
  have hden : 0 < 3*(m-1)*(m+2) := by positivity
  apply (div_le_iff₀ hden).2
  have hp : 0 ≤ (m-2)*(m+3)*(2-eta) := by positivity
  nlinarith

end OpticalCapacity.EntanglementStability

#print axioms OpticalCapacity.EntanglementStability.finite_effect_comparison
#print axioms OpticalCapacity.EntanglementStability.test_envelope
#print axioms OpticalCapacity.EntanglementStability.gaussian_second_moment_denominator
#print axioms OpticalCapacity.EntanglementStability.simulated_margin
#print axioms OpticalCapacity.EntanglementStability.maximum_pair_count
#print axioms OpticalCapacity.EntanglementStability.half_transmission_pair_count
#print axioms OpticalCapacity.EntanglementStability.group_excess_le_input
#print axioms OpticalCapacity.EntanglementStability.embedded_fidelity
#print axioms OpticalCapacity.EntanglementStability.leading_coefficient_ratio
