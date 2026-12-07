import OMAReductions.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
Credit: @manolosake
For each syndrome choose a single representative from the candidate list.
Whenever this decoder misses a listed word, at least one different word
has its syndrome. Charge the loss to all such competitors and average over
codes. The argument allows an arbitrary subprobability law on the list.
-/

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1.H1 := by
  classical
  intro w m D hD p L s pos total collide
  let cost : Fin (m+1) → Fin (w+1) → Fin (w+1) → ℝ :=
    fun c x y => if x = y then 0 else if s c x = s c y then 1 else 0
  have nonneg : ∀ c x y, 0 ≤ cost c x y := by
    intro c x y
    unfold cost
    split
    · exact le_rfl
    · split <;> norm_num
  have perPair : ∀ x y, (∑ c, cost c x y) ≤ ((m:ℝ)+1) / D := by
    intro x y
    by_cases h : x = y
    · simp only [cost, if_pos h, Finset.sum_const_zero]
      positivity
    · simpa only [cost, if_neg h] using collide x y h
  let bad : Fin (m+1) → ℝ := fun c =>
    ∑ x ∈ L, p x * ∑ y ∈ L, cost c x y
  have perWord : ∀ x, (∑ c, ∑ y ∈ L, cost c x y) ≤
      (L.card : ℝ) * (((m:ℝ)+1) / D) := by
    intro x
    rw [Finset.sum_comm]
    simpa only [nsmul_eq_mul] using
      L.sum_le_card_nsmul (fun y => ∑ c, cost c x y) (((m:ℝ)+1) / D)
        (fun y _ => perPair x y)
  have average : (∑ c, bad c) ≤ ∑ _ : Fin (m+1), (L.card : ℝ) / D := by
    unfold bad
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ x ∈ L, p x * ((L.card : ℝ) * (((m:ℝ)+1)/D)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (perWord x) (pos x)
      _ ≤ 1 * ((L.card : ℝ) * (((m:ℝ)+1)/D)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right total (by positivity)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty average
  let d : ℕ → Fin (w+1) := fun a =>
    if h : ∃ x ∈ L, s c x = a then Classical.choose h else 0
  have rep : ∀ x ∈ L, d (s c x) ∈ L ∧ s c (d (s c x)) = s c x := by
    intro x hx
    have h : ∃ y ∈ L, s c y = s c x := ⟨x,hx,rfl⟩
    simp only [d, dif_pos h]
    exact Classical.choose_spec h
  refine ⟨c,d,?_⟩
  apply le_trans (sub_le_sub_left hc (∑ x ∈ L, p x))
  change (∑ x ∈ L, p x) - (∑ x ∈ L, p x * ∑ y ∈ L, cost c x y) ≤ _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum ?_
  intro x hx
  by_cases ok : d (s c x) = x
  · rw [if_pos ok]
    exact sub_le_self _ (mul_nonneg (pos x) (Finset.sum_nonneg fun y _ => nonneg c x y))
  · rw [if_neg ok, sub_nonpos]
    obtain ⟨mem, eq⟩ := rep x hx
    have one : 1 ≤ ∑ y ∈ L, cost c x y := by
      have h := Finset.single_le_sum (f := fun y => cost c x y)
        (fun y _ => nonneg c x y) mem
      have hit : cost c x (d (s c x)) = 1 := by
        simp only [cost, if_neg (Ne.symm ok), if_pos eq.symm]
      exact hit.symm.le.trans h
    exact le_mul_of_one_le_right (pos x) one
