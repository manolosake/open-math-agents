import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AcoplamientoYFidelidad

theorem signos_coincidentes (x : ℝ) :
    (1 / 2 + x / 6) + (1 + x) / 6 = (1 + x) / 2 + (1 - x) / 6 := by
  ring

theorem cota_de_fidelidad (a b : ℝ) (h : a^2 + b^2 = 1) :
    (a^2 - b^2)^2 ≤ 4 * (1 - (a + b)^2 / 2) := by
  have identidad : 4 * (1 - (a + b)^2 / 2) - (a^2 - b^2)^2 = (a - b)^4 := by
    linear_combination -(4 + 2 * (a - b)^2) * h
  have no_negativo : 0 ≤ (a - b)^4 := by positivity
  linarith

theorem paso_con_descuento (a b m r D : ℝ)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hD : 1 ≤ D)
    (h : b ≤ (1 + r) * a + 3 * r * m) :
    b / (D * (1 + r)) ≤ a / D + 3 * r * m := by
  have D_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have factor_pos : 0 < 1 + r := by linarith
  have factor_mayor : 1 ≤ D * (1 + r) := by
    have aporte : 0 ≤ D * r := mul_nonneg (le_of_lt D_pos) hr
    linarith
  apply (div_le_iff₀ (mul_pos D_pos factor_pos)).2
  calc
    b ≤ (1 + r) * a + 3 * r * m := h
    _ ≤ (1 + r) * a + (3 * r * m) * (D * (1 + r)) := by
      have precio : 0 ≤ 3 * r * m := by positivity
      have expansion : 3 * r * m ≤ (3 * r * m) * (D * (1 + r)) := by
        simpa using mul_le_mul_of_nonneg_left factor_mayor precio
      linarith
    _ = (a / D + 3 * r * m) * (D * (1 + r)) := by
      field_simp
      ring

end AcoplamientoYFidelidad
