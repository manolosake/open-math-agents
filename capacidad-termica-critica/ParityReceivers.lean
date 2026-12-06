import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Algebraic estimates used in the decoder comparison. The operator extension,
large-block limit, and asymptotic capacity bounds are proved in the manuscript. -/

namespace OpticalCapacity.ParityReceivers

theorem coherent_norm (k : ℝ) : k^2+k = k*(k+1) := by ring

theorem singlet_amplitude (k : ℝ) (hk : 0 < k) :
    (k+1)^2 / (2*(k*(k+1))) = (1+1/k)/2 := by
  have h : k+1 ≠ 0 := by linarith
  field_simp
  ring

theorem curve_difference (g t : ℝ) :
    (1+2*t)*(g+t) - (1+g*t)*(2+t) = (2-g)*(t^2-1) := by ring

theorem paired_bound (g t : ℝ) (hg : 0 < g) (hu : g ≤ 2) (ht : 1 ≤ t) :
    (1+g*t)/(g+t) ≤ (1+2*t)/(2+t) := by
  have h₁ : 0 < g+t := by linarith
  have h₂ : 0 < 2+t := by linarith
  apply (div_le_div_iff₀ h₁ h₂).2
  have hsq : 0 ≤ t^2-1 := by nlinarith
  have h := mul_nonneg (sub_nonneg.mpr hu) hsq
  nlinarith [curve_difference g t]

theorem index_success (p w : ℝ) :
    w + (1-p)*w + (1-p)^2*w = (3-3*p+p^2)*w := by ring

theorem purity_budget {ι : Type*} (s : Finset ι) (c v : ι → ℝ) (d : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hv : ∀ i ∈ s, 1/2 ≤ v i)
    (h : ∑ i ∈ s, c i*v i ≤ d) : ∑ i ∈ s, c i ≤ 2*d := by
  have each : ∀ i ∈ s, c i ≤ 2*(c i*v i) := by
    intro i hi
    nlinarith [mul_nonneg (hc i hi) (sub_nonneg.mpr (hv i hi))]
  calc
    ∑ i ∈ s, c i ≤ ∑ i ∈ s, 2*(c i*v i) := Finset.sum_le_sum each
    _ = 2 * ∑ i ∈ s, c i*v i := (Finset.mul_sum ..).symm
    _ ≤ 2*d := by linarith

theorem subset_mean (t w : ℝ) : w + (t-w)/3 = t/3+2*w/3 := by ring

theorem ninety_percent : (1+(13-1)/(13+2) : ℚ)/2 = 9/10 := by norm_num

theorem feedback_center (t l : ℝ) :
    t - 2*(t/3+2*l/9) = (t-l)/3-l/9 := by ring

theorem feedback_curve_inverse (g : ℝ) (h : g < 1) :
    (((1+2*g)/(1-g))-1) / (((1+2*g)/(1-g))+2) = g := by
  have hn : 1-g ≠ 0 := by linarith
  field_simp
  ring

theorem high_gain_mass (g c p q : ℝ) (hc : c < 1)
    (h : g*p ≤ c*p + (1-c)*q) : (g-c)*p/(1-c) ≤ q := by
  apply (div_le_iff₀ (sub_pos.mpr hc)).2
  linarith

theorem finite_group_gain (d y : ℝ) :
    (1+d)*(y+2)-((1-2*d)*y+2-d) = 3*d*(y+1) := by ring

#print axioms coherent_norm
#print axioms singlet_amplitude
#print axioms curve_difference
#print axioms paired_bound
#print axioms index_success
#print axioms purity_budget
#print axioms subset_mean
#print axioms ninety_percent
#print axioms feedback_center
#print axioms feedback_curve_inverse
#print axioms high_gain_mass
#print axioms finite_group_gain

end OpticalCapacity.ParityReceivers
