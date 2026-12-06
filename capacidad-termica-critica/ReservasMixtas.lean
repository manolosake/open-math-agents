import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ReservasMixtas

theorem drift_per_position (g eps k j : ℝ) (hEps : 0 ≤ eps) (hIndex : j ≤ k)
    (hBudget : k * eps ≤ g / 4) :
    g / 2 ≤ g - 2 * j * eps := by
  have hDrift := mul_le_mul_of_nonneg_right hIndex hEps
  linarith

theorem net_yield (y m k : ℝ) (hk : 0 < k) (hBudget : 2 * m ≤ k * y) :
    y / 2 ≤ y - m / k := by
  have hSmall : m / k ≤ y / 2 := by
    apply (div_le_iff₀ hk).2
    linarith [show y / 2 * k = (k * y) / 2 by ring]
  linarith

theorem missing_flags (g k eta : ℝ) (hBudget : k * eta ≤ g / 32) :
    g / 8 - 2 * k * eta ≥ g / 16 := by
  linarith

theorem flagged_reserve (a : ℝ) :
    a * (2 * (1 - a / 2) - 1) = a - a ^ 2 := by
  ring

theorem example_fidelity : (1 : ℚ) - (1 / 5) / 2 = 9 / 10 := by
  norm_num

#print axioms drift_per_position
#print axioms net_yield
#print axioms missing_flags
#print axioms flagged_reserve
#print axioms example_fidelity

end ReservasMixtas
