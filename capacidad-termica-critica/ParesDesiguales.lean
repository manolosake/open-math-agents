import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Step bounds for the real scalars in the note. -/
namespace ParesDesiguales

/-- Defect from the square root when twice the leading scalar is at most one. -/
theorem lower_defect (a q k : ℝ) (ha : 2 * a ≤ 1) (hq : q ≤ a)
    (hroot : q ^ 2 = a ^ 2 - k / 2) : k / 2 ≤ a - q := by
  have hprod : k / 2 = (a - q) * (a + q) := by nlinarith only [hroot]
  rw [hprod]
  have hsum : a + q ≤ 1 := by linarith
  simpa using mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hq)

/-- Sign of the perturbed separable-branch bound at the proposed threshold. -/
theorem contamination_sign (x c ε : ℝ) (hx : 0 < x) (hc : 0 < c)
    (he : ε ≤ x / (c + x)) : -x * (1 - ε) + c * ε ≤ 0 := by
  have hmul := (le_div_iff₀ (add_pos hc hx)).1 he
  nlinarith only [hmul]

/-- The attainable PPT excess from two positive isotropic inputs beats the first. -/
theorem ppt_strict_gain (x y : ℝ) (hx : 0 < x) (hlt : x < 1) (hy : 0 < y) :
    x < (x + y) / (1 + x * y) := by
  have hden : 0 < 1 + x * y := by nlinarith [mul_pos hx hy]
  have hfact : 0 < y * ((1 - x) * (1 + x)) :=
    mul_pos hy (mul_pos (by linarith) (by linarith))
  apply (lt_div_iff₀ hden).2
  nlinarith only [hfact]
end ParesDesiguales
