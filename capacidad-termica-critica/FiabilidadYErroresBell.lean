import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace FiabilidadYErroresBell

/-- Denominator of the squared complex Gaussian likelihood moment. -/
theorem optical_moment_denominator (a b : ℝ) :
    (1 - a) ^ 2 + b ^ 2 + 2 * (a * (1 - a) - b ^ 2) = 1 - (a ^ 2 + b ^ 2) := by
  ring

/-- Unnormalized accepted Bell contrast in the bilateral parity comparison. -/
theorem parity_contrast (a b c d : ℝ) (h : a + b + c + d = 1) :
    2 * (a ^ 2 + c ^ 2) - ((a + c) ^ 2 + (b + d) ^ 2) = (2 * a - 1) * (1 - 2 * c) := by
  linear_combination (a + c - b - d - 1) * h

/-- Scalar inequality used after the population second-moment estimate. -/
theorem population_at_least_half (s : ℝ) (hs : 2 ≤ s) :
    2 * (s - 1 / 3) ^ 2 ≥ s ^ 2 + 2 * s / 3 := by
  have hprod : 0 ≤ s * (s - 2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hs)
  nlinarith only [hprod]

end FiabilidadYErroresBell
