import OMAReductions.R_oeis_a186255_R1

open OMA.S_oeis_a186255

private def nextValue (n v : ℕ) : ℕ :=
  Int.natAbs ((v : ℤ) - (Nat.gcd v (3 * (n + 1) - 1) : ℤ))

private theorem nextValue_eq (n : ℕ) (h : 1 ≤ n) :
    nextValue n (u n) = u (n + 1) := by
  cases n with
  | zero => omega
  | succ k => rfl

-- The Boolean test examines the current index before advancing the recurrence.
private def checkZeros : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | length + 1, n, v =>
      decide (v ≠ 0 ∨ (3*n+2).Prime) && checkZeros length (n+1) (nextValue n v)

private theorem checkZeros_sound {length n t : ℕ} (base : 1 ≤ n)
    (lo : n ≤ t) (hi : t < n+length) (pass : checkZeros length n (u n) = true)
    (zero : u t = 0) : (3*t+2).Prime := by
  induction length generalizing n with
  | zero => omega
  | succ length ih =>
    simp only [checkZeros, Bool.and_eq_true, decide_eq_true_eq, nextValue_eq n base] at pass
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact pass.1.resolve_left (by simpa using zero)
    · exact ih (by omega) (by omega) (by omega) pass.2

set_option maxRecDepth 12000 in
private theorem certificate : checkZeros 2998 3 8 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a186255_R1.H1 := by
  intro n lo hi zero
  have initial : u 3 = 8 := by decide +kernel
  apply checkZeros_sound (length := 2998) (n := 3) (by decide) lo (by omega) ?_ zero
  rw [initial]
  exact certificate
