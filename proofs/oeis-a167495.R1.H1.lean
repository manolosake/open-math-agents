import OMAReductions.R_oeis_a167495_R1

open OMA.S_oeis_a167495

-- When v = a n, this is the difference between indices n and n+1.
private def jump (n v : ℕ) : ℕ :=
  if (n + 1) % 2 = 1 then (n + 1).gcd v else (n - 1).gcd v

private theorem advance {n : ℕ} (hn : 1 ≤ n) :
    a (n + 1) = a n + jump n (a n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [a, jump, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_assoc]
  split <;> rfl

private theorem difference {n : ℕ} (hn : 1 ≤ n) : d n = jump n (a n) := by
  rw [d, advance hn]
  omega

-- Check the differences at 'length' consecutive indices, starting at n.
-- The state contains a n and the greatest difference already encountered.
private def checkRecords : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | length + 1, n, v, peak =>
    let g := jump n v
    decide (g ≤ peak ∨ g ≤ 3 ∨ g.Prime ∧ (g - 2).Prime) &&
      checkRecords length (n + 1) (v + g) (max peak g)

private theorem checkRecords_sound (length n peak t : ℕ) (hn : 1 ≤ n)
    (ht : n ≤ t) (hend : t < n + length) (hp : peak < d t)
    (record : ∀ m, 1 ≤ m → m < t → d m < d t) (large : 3 < d t)
    (pass : checkRecords length n (a n) peak = true) :
    (d t).Prime ∧ (d t - 2).Prime := by
  induction length generalizing n peak with
  | zero => omega
  | succ length ih =>
    change (decide (jump n (a n) ≤ peak ∨ jump n (a n) ≤ 3 ∨
      (jump n (a n)).Prime ∧ (jump n (a n) - 2).Prime) &&
      checkRecords length (n + 1) (a n + jump n (a n)) (max peak (jump n (a n)))) = true at pass
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨choice, tail⟩ := pass
    rw [← difference hn] at choice
    by_cases atTarget : n = t
    · subst n
      exact (choice.resolve_left (by omega)).resolve_left (by omega)
    · rw [← advance hn, ← difference hn] at tail
      exact ih (n + 1) (max peak (d n)) (by omega) (by omega) (by omega)
        (max_lt hp (record n hn (by omega))) tail

-- The certificate covers 10000 differences, including the full prefix requested in H1.
set_option maxRecDepth 32000 in
private theorem verified : checkRecords 10000 1 2 0 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n hn hhi recn hgt
  exact checkRecords_sound 10000 1 0 n (by decide) hn (by omega) (by omega) recn hgt verified
