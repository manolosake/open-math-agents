import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CapacidadOptica.Descarte

def puntuacion (A m r h : ℝ) : ℝ := h * (A - h) - m * r

theorem increment_same (A m r h : ℝ) :
    puntuacion (A + 1) (m + 1) r h - puntuacion A m r h = -(r - h) := by
  unfold puntuacion
  ring

theorem increment_up (A m r h : ℝ) :
    puntuacion (A + 1) (m + 1) r (h + 1) - puntuacion A m r h = A - h - r := by
  unfold puntuacion
  ring

theorem reverse_mean (A r h : ℝ) (hne : A - 2 * h ≠ 0) :
    (1 - (r - h) / (A - 2 * h)) * (-(r - h)) +
      ((r - h) / (A - 2 * h)) * (A - h - r) = 0 := by
  field_simp [hne]
  ring

theorem reverse_variance (d m r h : ℝ) (hne : (d + m + r - 1) - 2 * h ≠ 0) :
    let A := d + m + r - 1
    (1 - (r - h) / (A - 2 * h)) * (r - h)^2 +
      ((r - h) / (A - 2 * h)) * (A - h - r)^2 =
    r * (d - 1) - puntuacion A m r h := by
  dsimp [puntuacion]
  field_simp [hne]
  ring

theorem forward_moment (A m h j : ℝ) (hm : m ≠ 0) (hh : h ≠ 0)
    (ha : A - h ≠ 0) (hd : A - 2 * h ≠ 0) :
    let p := h * (A - h - m) / (m * (A - 2 * h))
    (1 - p) * (1 - j / (A - h)) + p * (1 - j / h) = 1 - j / m := by
  dsimp
  field_simp [hm, hh, ha, hd]
  ring

theorem ley_generadora (A r u f df : ℝ) (ha : A + 1 ≠ 0) :
    f - u * df / (A + 1) + u * (r * f - u * df) / (A + 1) =
      ((A + 1 + u * r) * f - u * (1 + u) * df) / (A + 1) := by
  field_simp [ha]
  ring

theorem extra_noise (N C cosine s : ℝ) (h : 2 * N + 1 - 2 * C = 1 - s) :
    2 * N + 1 - 2 * C * cosine = 1 - s + 2 * C * (1 - cosine) := by
  calc
    2 * N + 1 - 2 * C * cosine = (2 * N + 1 - 2 * C) + 2 * C * (1 - cosine) := by ring
    _ = _ := by rw [h]

end CapacidadOptica.Descarte
