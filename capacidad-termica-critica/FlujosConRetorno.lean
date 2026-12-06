import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FlujosConRetorno

/-- Shift bound for the exponent in the tapered part of the allocation. -/
theorem positive_part_shift (x displacement : ℝ) :
    max 0 (x - displacement) - max 0 x ≤ max 0 (-displacement) := by
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact add_nonneg (le_max_left 0 (-displacement)) (le_max_left 0 x)
  · linarith [le_max_right 0 x, le_max_right 0 (-displacement)]

/-- An input supplied by a rule whose base is later has a smaller taper. -/
theorem later_positive_part (x displacement : ℝ) (hd : displacement ≤ 0) :
    max 0 x ≤ max 0 (x - displacement) := by
  apply max_le
  · exact le_max_left 0 (x - displacement)
  · linarith [le_max_right 0 (x - displacement)]

/-- Exponent charged at the extraction level when replenishing the far edge. -/
theorem replenishment_exponent (s damping baseline j depth : ℝ) :
    -s * (j + depth) - damping * depth + baseline * depth =
      -s * j - (s + damping - baseline) * depth := by
  ring

#print axioms positive_part_shift
#print axioms later_positive_part
#print axioms replenishment_exponent

end FlujosConRetorno
