import OMAStatements.S_oeis_a335653
import Mathlib

/-!
The 22 low bits contain every set bit of every odd integer in this problem.
After testing those bits, every remaining one-bit change just adds a power of
two. This separates the exceptional integer from the smaller integers for
which all 22 immediately computable neighbours are composite.
-/

namespace OMA.R_oeis_a335653_R1

/-- The proposed first zero really is a zero. -/
def H1 : Prop := ∀ p j : ℕ, p.Prime → p ^^^ 2131099 ≠ 2 ^ j

/-- Find a high-bit prime neighbour only for smaller odd integers that
survive every low-bit test. -/
def H2 : Prop := ∀ n : ℕ, n < 1065549 →
    (∀ j : Fin 22, ¬ (2 ^ j.val ^^^ (2 * n + 1)).Prime) →
    ∃ j : ℕ, 22 ≤ j ∧ (2 * n + 1 + 2 ^ j).Prime

private theorem flip_twice (m j : ℕ) :
    (2 ^ j ^^^ m) ^^^ m = 2 ^ j := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem high_flip (m j : ℕ) (h : m < 2 ^ j) :
    2 ^ j ^^^ m = m + 2 ^ j := by
  have hm := Nat.xor_mod_two_pow (a := 2 ^ j) (b := m) (n := j)
  have hd := Nat.xor_div_two_pow (a := 2 ^ j) (b := m) (n := j)
  rw [Nat.mod_self, Nat.zero_xor, Nat.mod_eq_of_lt h] at hm
  rw [Nat.div_self (by positivity), Nat.div_eq_of_lt h, Nat.xor_zero] at hd
  simpa [hm, hd] using (Nat.mod_add_div (2 ^ j ^^^ m) (2 ^ j)).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335653.main := by
  intro hzero hrest
  refine ⟨hzero, fun n hn => ?_⟩
  by_cases h : ∃ j : Fin 22, (2 ^ j.val ^^^ (2 * n + 1)).Prime
  · obtain ⟨j, hp⟩ := h
    exact ⟨_, j.val, hp, flip_twice _ _⟩
  · obtain ⟨j, hj, hp⟩ := hrest n hn (fun i hi => h ⟨i, hi⟩)
    have hm : 2 * n + 1 < 2 ^ j :=
      lt_of_lt_of_le (by omega : 2 * n + 1 < 2 ^ 22) (Nat.pow_le_pow_right (by decide) hj)
    exact ⟨_, j, hp, high_flip _ _ hm ▸ flip_twice _ _⟩

end OMA.R_oeis_a335653_R1
