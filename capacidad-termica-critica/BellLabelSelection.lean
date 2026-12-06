import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace OpticalCapacity.BellLabelSelection

/-- The target weight after secret substitutions is the detector's input prior. -/
theorem substituted_prior (y q : ℝ) (hq : 1 - q ≠ 0) :
    (1 - q) * ((1 + (y + q / 2) / (1 - q)) / 2) + q / 4 = (1 + y) / 2 := by
  field_simp [hq]
  ring

/-- The two Bayes weights determine the entanglement threshold of the selected references. -/
theorem precision_threshold (p f : ℝ)
    (hd : 0 < p * (1 - f) + 3 * f * (1 - p)) :
    1 / 2 < p * (1 - f) / (p * (1 - f) + 3 * f * (1 - p)) ↔
      3 * f < p * (1 + 2 * f) := by
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> nlinarith only [h]

/-- At the limiting prior, a precision of three quarters is the strict threshold. -/
theorem limiting_threshold (p : ℝ) (hd : 0 < 3 - 2 * p) :
    1 / 2 < p / (3 - 2 * p) ↔ 3 / 4 < p := by
  rw [lt_div_iff₀ hd]
  constructor <;> intro h <;> linarith

/-- A distinguished test has success-weighted Bell excess equal to its testing gap. -/
theorem binary_gain (a b : ℝ) (hab : a + 3 * b ≠ 0) :
    ((a + 3 * b) / 4) * (2 * (a / (a + 3 * b)) - 1) = (a - 3 * b) / 4 := by
  field_simp [hab]
  ring

#print axioms substituted_prior
#print axioms precision_threshold
#print axioms limiting_threshold
#print axioms binary_gain

end OpticalCapacity.BellLabelSelection
