import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace RetornoPuro

theorem thin_probability (desired proposal : ℝ)
    (hProposal : 0 < proposal) (hDesired : 0 ≤ desired)
    (hBound : desired ≤ proposal) :
    0 ≤ desired / proposal ∧ desired / proposal ≤ 1 ∧
    proposal * (desired / proposal) = desired := by
  refine ⟨div_nonneg hDesired hProposal.le, (div_le_one hProposal).2 hBound, ?_⟩
  field_simp [ne_of_gt hProposal]

theorem bell_pair_geometric_concurrence (a b : ℝ) (hNorm : a ^ 2 + b ^ 2 = 1) :
    1 - 2 * (1 - (a + b) ^ 2 / 2) = 2 * a * b := by
  nlinarith

theorem weighted_loss (p p' dimension epsilon f f' : ℝ)
    (hp' : 0 < p') (hLe : p' ≤ p)
    (hExcess : 1 / 2 + dimension * epsilon / 2 ≤ f)
    (hBound : p * (f - 1 / 2) - dimension * epsilon * p / 2 ≤ p' * (f' - 1 / 2)) :
    f - dimension * epsilon / 2 ≤ f' := by
  have hNonneg : 0 ≤ f - 1 / 2 - dimension * epsilon / 2 := by
    linarith
  have hMultiply := mul_le_mul_of_nonneg_right hLe hNonneg
  have hScaled : p' * (f - dimension * epsilon / 2) ≤ p' * f' := by
    linarith [show p * (f - 1 / 2) - dimension * epsilon * p / 2 =
      p * (f - 1 / 2 - dimension * epsilon / 2) by ring,
      show p' * (f - dimension * epsilon / 2) =
        p' * (f - 1 / 2 - dimension * epsilon / 2) + p' / 2 by ring,
      show p' * f' = p' * (f' - 1 / 2) + p' / 2 by ring]
  by_contra! h
  exact (not_lt_of_ge hScaled) (mul_lt_mul_of_pos_left h hp')

theorem strict_filter_example :
    ((1 : ℚ) + 1 / 4) ^ 2 / 4 * (16 / 25) = 1 / 4 := by
  norm_num

#print axioms thin_probability
#print axioms bell_pair_geometric_concurrence
#print axioms weighted_loss
#print axioms strict_filter_example

end RetornoPuro
