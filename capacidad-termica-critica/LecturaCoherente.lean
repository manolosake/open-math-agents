import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LecturaCoherente

/-- Relation between the ratios of binomial masses with N-1 and N-2 trials. -/
theorem binomial_ratio_difference (n r m : ℝ) (hn : n ≠ 0)
    (hn₁ : n - 1 ≠ 0) (hr : r ≠ 0) :
    m * (m - 1) / (n * (n - 1) * r ^ 2) - (m / (n * r)) ^ 2 =
      -(m * (n - m)) / (n ^ 2 * (n - 1) * r ^ 2) := by
  field_simp [hn, hn₁, hr]
  ring

/-- Recentring the mixed discrete difference of a component of the flag. -/
theorem recenter_mixed_difference (x s f0 f1 f2 : ℝ) :
    (1 + x) * f0 - 2 * s * f1 + (1 - x) * f2 =
      (1 - x) * (f2 - 2 * f1 + f0) +
        2 * (1 - x - s) * (f1 - f0) + 2 * (1 - s) * f0 := by
  ring

/-- Quadratic remainder for the square root, including the endpoint zero. -/
theorem sqrt_linearization (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt x = 1 + (x - 1) / 2 - (Real.sqrt x - 1) ^ 2 / 2 := by
  calc
    Real.sqrt x = 1 + ((Real.sqrt x) ^ 2 - 1) / 2 -
        (Real.sqrt x - 1) ^ 2 / 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

#print axioms binomial_ratio_difference
#print axioms recenter_mixed_difference
#print axioms sqrt_linearization

end LecturaCoherente
