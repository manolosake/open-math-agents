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
For two nonzero binary Pauli labels, find a third anticommuting with
both. If neither initial witness works for both, use their sum. Each
edge reindexes the ensemble by a bijection, preserving multiplicity.
-/

private lemma bit_zero (b : ZMod 2) (h : b ≠ 1) : b = 0 := by
  have exhaustive : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact (exhaustive b).resolve_right h

theorem OMA.solution : OMA.R_quadratic_two_way_capacity_additive_gaussian_noise_R2_H3_R1.H3 := by
  intro v m T B symm nd addB move u z
  obtain ⟨a, ha⟩ := nd u
  obtain ⟨b, hb⟩ := nd z
  have common : ∃ w, B u w = 1 ∧ B z w = 1 := by
    by_cases za : B z a = 1
    · exact ⟨a, ha, za⟩
    by_cases ub : B u b = 1
    · exact ⟨b, ub, hb⟩
    have ne : a ≠ b := by
      intro h
      exact za (h.symm ▸ hb)
    obtain ⟨w, hw⟩ := addB a b ne
    exact ⟨w, by rw [hw, ha, bit_zero _ ub, add_zero],
      by rw [hw, bit_zero _ za, hb, zero_add]⟩
  obtain ⟨w, uw, zw⟩ := common
  obtain ⟨e, he⟩ := move u w uw
  obtain ⟨f, hf⟩ := move w z ((symm w z).trans zw)
  exact ⟨f.trans e, fun c => (he (f c)).trans (hf c)⟩
