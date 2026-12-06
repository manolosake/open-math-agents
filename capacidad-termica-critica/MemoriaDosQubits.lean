import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MemoriaDosQubits

/-- Determinant of the two-variable Haar block after subtracting 2/15. -/
theorem haar_minor (t : ℝ) :
    ((13 + 5*t)/15) * ((4 + 2*t)/15) - (2*(1+t))/9
    = (10*t^2 - 4*t + 2)/225 := by
  ring

theorem haar_polynomial_positive (t : ℝ) : 0 < 10*t^2 - 4*t + 2 := by
  nlinarith [sq_nonneg (t - 1/5)]

/-- The sufficient cutoff for a non-increasing accepted Bell excess. -/
theorem gain_cutoff (u y : ℝ) (hu : 0 ≤ u) (hy : y ≤ 1) (hcut : 8*u ≤ y) :
    4*(1+y)*u ≤ y := by
  have hprod : (1+y)*(4*u) ≤ 2*(4*u) := by
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith only [hprod, hcut]

/-- The empty subset factors out of the two-probe insertion expansion. -/
theorem two_probe_product (a b K : ℝ) :
    (1+K*a)*(1+K*b)-1 = K*a+K*b+K^2*a*b := by
  ring

end MemoriaDosQubits
