import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace OpticalCapacity.CoherentOutput

open scoped BigOperators

/-- Combining the square-root bounds for the fine Kraus leaves of a public record. -/
theorem aggregate_square {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, w i ≤ u i * v i) :
    (∑ i ∈ s, w i)^2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 := by
  have hn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  have hc : (∑ i ∈ s, w i) ≤ ∑ i ∈ s, u i * v i := Finset.sum_le_sum hb
  calc
    _ ≤ (∑ i ∈ s, u i * v i)^2 := by
      simpa only [pow_two] using mul_self_le_mul_self hn hc
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq s u v

/-- The determinant product is at most the probe expectation times total trace. -/
theorem product_extremes (a b c d h z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hmin : a*c ≤ h) (hmax : b*d ≤ z) :
    (a*b)*(c*d) ≤ h*z := by
  calc
    _ = (a*c)*(b*d) := by ring
    _ ≤ h*z := mul_le_mul hmin hmax (mul_nonneg hb hd) (le_trans (mul_nonneg ha hc) hmin)

/-- The physical probe recovers the excess divided by the lightest latent Bell weight. -/
theorem normal_form_ratio (x p b ell : ℝ) (hp : p ≠ 0) (hb : b ≠ 0) (he : ell ≠ 0) :
    (x/p)*(1/ell)/(b/(p*ell)) = x/b := by
  field_simp

/-- A spectral lower bound of one eighth makes the forward product filter uniformly cheap. -/
theorem filter_success (u tr norm : ℝ) (hn : 0 < norm) (ht : norm ≤ tr)
    (hu : tr/8 ≤ u) : 1/8 ≤ u/norm := by
  apply (le_div_iff₀ hn).2
  linarith

#print axioms aggregate_square
#print axioms product_extremes
#print axioms normal_form_ratio
#print axioms filter_success

end OpticalCapacity.CoherentOutput
