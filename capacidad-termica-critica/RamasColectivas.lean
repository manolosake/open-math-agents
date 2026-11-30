import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RamasColectivas

/-- Algebra in the angular maximization for one pair of singular values. -/
theorem angular_identity (t k c : ℝ) :
    (t - k * c) ^ 2 - (t ^ 2 - k ^ 2) * (1 - c ^ 2) = (t * c - k) ^ 2 := by
  ring

/-- The squared sector bound at p = 3/2 with singular values a² and b². -/
theorem three_halves_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8 * (a * b ^ 2 - b * a ^ 2) ^ 2 ≤
      (a ^ 3 + b ^ 3) ^ 2 - (a * b ^ 2 + b * a ^ 2) ^ 2 := by
  have h : 0 ≤ (a - b) ^ 4 * (a ^ 2 + 4 * a * b + b ^ 2) := by
    positivity
  have identity :
      (a ^ 3 + b ^ 3) ^ 2 - (a * b ^ 2 + b * a ^ 2) ^ 2 -
        8 * (a * b ^ 2 - b * a ^ 2) ^ 2 =
      (a - b) ^ 4 * (a ^ 2 + 4 * a * b + b ^ 2) := by
    ring
  exact sub_nonneg.mp (identity.symm ▸ h)

#print axioms angular_identity
#print axioms three_halves_bound

end RamasColectivas
