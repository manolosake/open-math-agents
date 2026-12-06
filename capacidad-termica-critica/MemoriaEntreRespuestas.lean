import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MemoriaEntreRespuestas

/-- The old CMI survives once, while the additional CMI is divided by k. -/
theorem amortized_bound (old delta m k : ℝ)
    (hk : 0 < k) (h : delta ≤ 2 * m) :
    (k * old + delta) / (2 * k) ≤ old / 2 + m / k := by
  have heq : old / 2 + m / k = (k * old + 2 * m) / (2 * k) := by
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (add_le_add_left h _) (mul_nonneg (by norm_num) hk.le)

/-- The cloner marginal contracts the Bloch vector by the stated factor. -/
theorem cloner_marginal (k : ℝ) (hk : k ≠ 0) :
    2 * ((2 * k + 1) / (3 * k)) - 1 = (k + 2) / (3 * k) := by
  field_simp
  ring

/-- Total variation in the two-outcome Pauli comparison for a Bell overlap F. -/
theorem pauli_contrast (F : ℝ) :
    2 * ((1 + 2 * F) / 3 - 2 / 3) = 2 * (2 * F - 1) / 3 := by
  ring

end MemoriaEntreRespuestas
