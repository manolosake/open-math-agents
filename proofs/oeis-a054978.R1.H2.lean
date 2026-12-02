import OMAReductions.R_oeis_a054978_R1

open OMA.S_oeis_a054978

/-- Each stage of the lucky sieve selects entries of the preceding odd sequence. -/
private theorem sieve_mod_two (s j : ℕ) : luckySieve s j % 2 = 1 := by
  induction s generalizing j with
  | zero => simp [luckySieve]
  | succ s ih => exact ih _

private theorem even_difference {u v : ℕ} (h : u % 2 = v % 2) :
    ((u : ℤ) - v).natAbs % 2 = 0 := by
  omega

/-- A difference of two odd entries is even. All subsequent differences are even as well. -/
private theorem row_mod_two (t j : ℕ) : gilbreathRow (t + 1) j % 2 = 0 := by
  induction t generalizing j with
  | zero =>
    apply even_difference
    exact (sieve_mod_two (j + 1) (j + 1)).trans (sieve_mod_two j j).symm
  | succ t ih =>
    apply even_difference
    exact (ih (j + 1)).trans (ih j).symm

theorem OMA.solution : OMA.R_oeis_a054978_R1.H2 := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => exact row_mod_two n 0
