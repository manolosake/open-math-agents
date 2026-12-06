import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar parts of the support comparison, the receiver construction, and
the transverse recurrence. The operational and limiting statements are
proved analytically in the accompanying manuscript. -/

namespace OpticalCapacity.BasisSupport

theorem feedback_odds (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    (2 - (1-x)/(1+2*x)) / ((1-x)/(1+2*x)) = (1+5*x)/(1-x) := by
  have hd : 1+2*x ≠ 0 := by linarith
  have hm : 1-x ≠ 0 := by linarith
  field_simp
  ring

theorem transverse_difference (d v : ℝ) :
    (1-2*d+v)^2-(1-v^2) = 2*(v-2*d) + 2*((v-d)^2+d^2) := by ring

theorem threshold_polynomial (x : ℝ) :
    (1+2*x)^2-(2+x)*(1-x) = 5*x^2+5*x-1 := by ring

theorem two_site_numerator (x : ℝ) :
    (1+2*x)^2-(1-x)^2 = 6*x+3*x^2 := by ring

theorem two_site_denominator (x : ℝ) :
    (2+x)^2+(1-x)^2 = 5+2*x+2*x^2 := by ring

theorem doubled_cost (z : ℝ) (hz : z ≠ 0) :
    (1+z^2)/4 = z / (2*(2*z/(1+z^2))) := by
  have hq : 1+z^2 ≠ 0 := by nlinarith [sq_nonneg z]
  field_simp
  ring

theorem finite_logical_fidelity (y n : ℝ) (hy : 1 ≤ y) (hn : y < n) :
    y ≤ (n*y-1)/(n-y) := by
  apply (le_div_iff₀ (sub_pos.mpr hn)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+1 by linarith)]

theorem rectangle_amgm (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem likelihood_range (l u z : ℝ) (hl : l ≤ z) (hu : z ≤ u) :
    z^2 ≤ (l+u)*z-l*u := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem likelihood_square (l u m : ℝ) :
    4*l*u*((l+u)*m-l*u) ≤ (l+u)^2*m^2 := by
  nlinarith [sq_nonneg ((l+u)*m-2*l*u)]

theorem two_receiver_margin (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ 1/3) :
    d*(1-d) ≤ 4*d*(1-2*d) := by
  have h : 0 ≤ 3-7*d := by linarith
  nlinarith [mul_nonneg hd h]

theorem new_bias_gap (d v : ℝ) (hv : 0 ≤ v) :
    (1-2*d/(1+v))-(1-v)/(1+v)=2*(v-d)/(1+v) := by
  have hn : 1+v ≠ 0 := by linarith
  field_simp
  ring

#print axioms feedback_odds
#print axioms transverse_difference
#print axioms threshold_polynomial
#print axioms two_site_numerator
#print axioms two_site_denominator
#print axioms doubled_cost
#print axioms finite_logical_fidelity
#print axioms rectangle_amgm
#print axioms likelihood_range
#print axioms likelihood_square
#print axioms two_receiver_margin
#print axioms new_bias_gap

end OpticalCapacity.BasisSupport
