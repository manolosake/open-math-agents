import OMAReductions.R_oeis_a358692_R1_H3_R1

open OMA.S_oeis_a358692

private lemma tail_odd (j : ℕ) : Odd (s (j + 1)) := by
  let i := 2 * (j + 1) - 1
  have hne : Nat.nth Nat.Prime i ≠ 2 := by
    have h := Nat.add_two_le_nth_prime i
    dsimp [i] at *
    omega
  obtain ⟨w, hw⟩ := (Nat.prime_nth_prime i).odd_of_ne_two hne
  refine ⟨(w : ℤ), ?_⟩
  simp only [s, Nat.succ_ne_zero, if_false]
  exact_mod_cast hw

private lemma recover_half {x : ℤ} (hx : Even x) : |x| = 2 * (|x| / 2) := by
  obtain ⟨z, hz⟩ := hx
  rw [hz, ← two_mul z, abs_mul]
  norm_num

theorem OMA.solution : OMA.R_oeis_a358692_R1_H3_R1.H1 := by
  let D : (ℕ → ℤ) → (ℕ → ℤ) := fun f j => |f (j + 1) - f j|
  let gaps : ℕ → ℤ := fun j => |s (j + 2) - s (j + 1)| / 2
  change ∀ n j : ℕ, g (n + 1) (j + 1) = 2 * (D^[n] gaps) j
  intro n
  induction n with
  | zero =>
    intro j
    change |s (j + 2) - s (j + 1)| = 2 * (|s (j + 2) - s (j + 1)| / 2)
    exact recover_half ((tail_odd (j + 1)).sub_odd (tail_odd j))
  | succ n ih =>
    intro j
    rw [Function.iterate_succ_apply']
    change |g (n + 1) ((j + 1) + 1) - g (n + 1) (j + 1)| =
      2 * |(D^[n] gaps) (j + 1) - (D^[n] gaps) j|
    rw [ih (j + 1), ih j, ← mul_sub, abs_mul]
    norm_num
