import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A local lemma for the review of proposal #142682. This is an implication for
a rate function on (0,1). It assumes monotonicity and the dyadic estimate.
It does not define the physical capacity or establish either assumption.
-/
namespace OpticalCapacity

/-- A lower bound from any dyadic tail extends to all smaller positive margins.
Only monotonicity inside the physical interval is used. -/
theorem dyadic_tail (Q : ℝ → ℝ) (c : ℝ) (N : ℕ) (hc : 0 ≤ c)
    (hmono : ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → Q x ≤ Q y)
    (hgrid : ∀ k : ℕ, N ≤ k → c * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ Q ((1 / 2 : ℝ) ^ k))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hsmall : δ ≤ (1 / 2 : ℝ) ^ N) :
    c / 4 * δ ^ 2 ≤ Q δ := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hN : 0 < r ^ N := pow_pos hr N
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hδ hN) ((div_le_one hN).2 hsmall) hr hr1
  have lo := (lt_div_iff₀ hN).1 hlo
  have hi := (div_le_iff₀ hN).1 hhi
  let k := n + 1 + N
  have hk : N ≤ k := Nat.le_add_left N (n + 1)
  have hl : r ^ k < δ := by
    dsimp [k]
    rw [pow_add]
    exact lo
  have hu : δ ≤ 2 * r ^ k := by
    dsimp [k]
    rw [pow_add, pow_succ]
    calc
      δ ≤ r ^ n * r ^ N := hi
      _ = 2 * (r ^ n * r * r ^ N) := by dsimp [r]; ring
  have hs : δ ^ 2 ≤ (2 * r ^ k) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ 2 * r ^ k + δ by linarith only [hu, hδ])]
  calc
    c / 4 * δ ^ 2 ≤ c * (r ^ k) ^ 2 := by
      nlinarith only [mul_nonneg hc (sub_nonneg.mpr hs)]
    _ ≤ Q (r ^ k) := hgrid k hk
    _ ≤ Q δ := hmono _ _ (pow_pos hr k) hl.le hδ1

end OpticalCapacity
