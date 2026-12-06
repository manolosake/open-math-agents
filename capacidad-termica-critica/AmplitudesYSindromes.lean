import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AmplitudesYSindromes

theorem derivada_de_fidelidad (p q dp dq : ℝ) (hp : 0 < p) (hs : 2 * q = p) :
    ((2 * dq - dp) * p - (2 * q - p) * dp) / p^2 = (2 * dq - dp) / p := by
  rw [hs, sub_self, zero_mul, sub_zero]
  field_simp [ne_of_gt hp]
  ring

theorem mejora_del_exponente :
    (2 : ℚ) < 61057689 / 16777216 ∧
    (61057689 : ℚ) / 16777216 < 61138877 / 16777216 := by
  norm_num

theorem exponente_de_ventana :
    (((61057689 : ℚ) / 16777216) - 2) /
      (((61057689 : ℚ) / 16777216) - 1) =
      27503257 / 44280473 := by
  norm_num

end AmplitudesYSindromes
