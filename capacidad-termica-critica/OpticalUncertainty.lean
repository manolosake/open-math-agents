import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace OpticalCapacity.OpticalUncertainty

/-- Removing the common Gaussian observation leaves these dephasing variances. -/
theorem remaining_variances (t u : ℝ) (h : t+u ≠ 0) :
    t-t*u/(t+u)=t^2/(t+u) ∧ u-t*u/(t+u)=u^2/(t+u) := by
  constructor <;> field_simp <;> ring

/-- Squared difference of the residual amplitudes divided by twice the common variance. -/
theorem information_factor (t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    ((u-t)^2/(t+u))/(2*(t*u/(t+u)))=(u-t)^2/(2*t*u) := by
  have h : t+u ≠ 0 := by linarith
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp [h, ht0, hu0]
  ring_nf
  simp

/-- Loss in squared overlap for a Bell test with a separable success comparison. -/
theorem bell_loss (h k : ℝ) (hn : h^2+k^2=1) :
    1-(h+k)^2/2=1/2-h*k := by nlinarith

/-- Completing a square gives the best positional Gaussian variance at second order. -/
theorem gaussian_comparison (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*(1+v)^2+b*(1-v)^2 = 4*a*b/(a+b)+(a+b)*(v-(b-a)/(a+b))^2 := by
  have h : a+b ≠ 0 := by linarith
  field_simp
  ring

/-- In an unbalanced edge, the success weight times its excess is the optical contrast. -/
theorem branch_contrast (g m h l c : ℝ) (hn : h+l ≠ 0) :
    (g*m*(h+l))*((c-l)/(h+l))=g*m*(c-l) := by
  field_simp [hn]
  ring

/-- The residual coherent component increases the one-error ratio by the stated factor. -/
theorem mixture_factor (c l : ℝ) (hc : c ≠ 1) (hl : l ≠ 1) (hz : l ≠ 0) :
    ((c-l)/(1-l))/(1-(c-l)/(1-l))*((1+1/l)/(1-l))
    =(c-l)*(1+1/l)/((1-c)*(1-l)) := by
  have h1 : 1-l ≠ 0 := by intro h; apply hl; linarith
  have h2 : 1-c ≠ 0 := by intro h; apply hc; linarith
  have h3 : 1-(c-l)/(1-l)=(1-c)/(1-l) := by field_simp [h1]
  rw [h3]
  field_simp [h1,h2,hz]
  ring_nf
  simp

#print axioms remaining_variances
#print axioms information_factor
#print axioms bell_loss
#print axioms gaussian_comparison
#print axioms branch_contrast
#print axioms mixture_factor
end OpticalCapacity.OpticalUncertainty
