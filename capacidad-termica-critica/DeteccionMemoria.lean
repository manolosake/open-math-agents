import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CapacidadOptica.DeteccionMemoria

theorem coeficiente_log_no_negativo (a s u : ℝ)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (h1 : u ≤ 1) (ha : s * u ≤ a) (n : ℕ) :
    0 ≤ a + s * (-u) ^ (n + 1) := by
  have hpow : u ^ (n + 1) ≤ u := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (n := n) hu h1) hu
  have habs : -(u ^ (n + 1)) ≤ (-u) ^ (n + 1) := by
    simpa [abs_pow, abs_of_nonneg hu] using
      (abs_le.mp (le_rfl : |(-u) ^ (n + 1)| ≤ |(-u) ^ (n + 1)|)).1
  have hlow : -u ≤ (-u) ^ (n + 1) := by linarith
  linarith [mul_le_mul_of_nonneg_left hlow hs]

theorem cota_del_reagrupamiento (total real groups : ℝ)
    (ht : 0 < total) (hr : 0 ≤ real) (hg : 1 ≤ groups)
    (hnext : total ≤ (groups + 1) * real) :
    1 / groups ≤ 2 * real / total := by
  have hgpos : 0 < groups := by linarith
  have hscaled := mul_le_mul_of_nonneg_right hg hr
  rw [div_le_div_iff₀ hgpos ht]
  nlinarith

theorem descarte_reduce_fraccion (total real removed : ℝ)
    (ht : 0 < total - removed) (hr : real ≤ total) (hd : 0 ≤ removed) :
    (real - removed) / (total - removed) ≤ real / total := by
  have htpos : 0 < total := by linarith
  rw [div_le_div_iff₀ ht htpos]
  nlinarith [mul_le_mul_of_nonneg_right hr hd]

end CapacidadOptica.DeteccionMemoria
