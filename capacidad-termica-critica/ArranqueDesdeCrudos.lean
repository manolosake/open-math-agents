import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ArranqueDesdeCrudos

theorem calibrated_ratio (alpha beta dIn dOut : ℝ)
    (hAlpha : 0 < alpha) (hOut : 0 < dOut) :
    (beta / dOut) / (alpha / dIn) = beta * dIn / (alpha * dOut) := by
  field_simp [ne_of_gt hAlpha, ne_of_gt hOut]
  exact Or.inl (mul_comm alpha dOut)

theorem calibrated_step (alpha beta dIn dOut factor : ℝ)
    (hAlpha : 0 < alpha) (hOut : 0 < dOut)
    (h : factor * (alpha * dOut) ≤ beta * dIn) :
    factor ≤ (beta / dOut) / (alpha / dIn) := by
  rw [calibrated_ratio alpha beta dIn dOut hAlpha hOut]
  exact (le_div_iff₀ (mul_pos hAlpha hOut)).2 h

theorem crossing_exponent (r s : ℝ) (hs : 1 < s) :
    (r - 2) * (1 - (s - 2) / (s - 1)) = (r - 2) / (s - 1) := by
  have hDen : s - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hs)
  field_simp [hDen]
  ring

theorem certified_exponents :
    (2 : ℚ) < 7642347 / 2097152 ∧
    (7642347 : ℚ) / 2097152 < 61138877 / 16777216 ∧
    (61138877 : ℚ) / 16777216 < 61139205 / 16777216 := by
  norm_num

theorem exact_window_exponents :
    (((7642347 : ℚ) / 2097152) - 2) / (((61138877 : ℚ) / 16777216) - 1) =
      27584344 / 44361661 ∧
    (((61138877 : ℚ) / 16777216) - 2) / (((61138877 : ℚ) / 16777216) - 1) =
      27584445 / 44361661 := by
  norm_num

#print axioms calibrated_step
#print axioms crossing_exponent
#print axioms certified_exponents
#print axioms exact_window_exponents

end ArranqueDesdeCrudos
