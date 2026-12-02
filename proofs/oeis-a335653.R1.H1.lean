import OMAReductions.R_oeis_a335653_R1

/-!
A335653 at index 1065549. For flips above the 22 low positions, the six
divisors use the covering congruences recorded in the catalogue statement.
The low positions are certified separately by explicit proper divisors.
See https://mathoverflow.net/questions/363083/hamming-distance-to-primes .
-/

namespace A335653

private def cover : Fin 24 → ℕ :=
  ![5, 3, 13, 3, 5, 3, 241, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 7, 3]

private theorem cover_spec : ∀ i : Fin 24,
    2 ≤ cover i ∧ cover i ≤ 241 ∧ 2 ^ 24 ≡ 1 [MOD cover i] ∧
      (2131099 + 2 ^ i.val) % cover i = 0 := by decide

private theorem add_pow_not_prime (j : ℕ) : ¬ (2131099 + 2 ^ j).Prime := by
  let i : Fin 24 := ⟨j % 24, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hq, hbound, hperiod, hres⟩ := cover_spec i
  have hpow : 2 ^ j ≡ 2 ^ i.val [MOD cover i] := by
    calc
      2 ^ j = 2 ^ (i.val + 24 * (j / 24)) := by rw [Nat.mod_add_div]
      _ = 2 ^ i.val * (2 ^ 24) ^ (j / 24) := by rw [pow_add, pow_mul]
      _ ≡ 2 ^ i.val * 1 ^ (j / 24) [MOD cover i] :=
        (Nat.ModEq.refl _).mul (hperiod.pow _)
      _ = _ := by simp
  have hd : cover i ∣ 2131099 + 2 ^ j :=
    Nat.dvd_of_mod_eq_zero (Eq.trans (show (2131099 + 2 ^ j) % cover i = _ from
      (Nat.ModEq.refl 2131099).add hpow) hres)
  intro hp
  have he := (Nat.dvd_prime_two_le hp hq).mp hd
  exact (lt_of_lt_of_le (by decide : 241 < 2131099) (Nat.le_add_right _ (2^j))).not_ge (he ▸ hbound)

private def lowDivisor : Fin 22 → ℕ :=
  ![2, 19, 13, 199, 3, 3, 37, 31, 5, 3, 3, 3, 5, 3, 13, 971, 5, 3, 17, 3, 5, 83]

private theorem lowDivisor_spec : ∀ k : Fin 22,
    2 ≤ lowDivisor k ∧ lowDivisor k < (2 ^ k.val ^^^ 2131099) ∧
      (2 ^ k.val ^^^ 2131099) % lowDivisor k = 0 := by decide

private theorem small_bits (k : Fin 22) : ¬ (2 ^ k.val ^^^ 2131099).Prime := by
  obtain ⟨hq, hlt, hmod⟩ := lowDivisor_spec k
  intro hp
  exact hlt.ne ((Nat.dvd_prime_two_le hp hq).mp (Nat.dvd_of_mod_eq_zero hmod))

/-- No prime is obtained by flipping a single bit of 2131099. -/
theorem no_prime_flip (p j : ℕ) (hp : p.Prime) : p ^^^ 2131099 ≠ 2 ^ j := by
  intro h
  have he : p = 2 ^ j ^^^ 2131099 := by
    have h' : (p ^^^ 2131099) ^^^ 2131099 = (2 ^ j) ^^^ 2131099 := congrArg (· ^^^ 2131099) h
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h'
  by_cases hj : j < 22
  · exact small_bits ⟨j, hj⟩ (he ▸ hp)
  · have hlt : 2131099 < 2 ^ j := lt_of_lt_of_le (by decide : 2131099 < 2 ^ 22)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hm := Nat.xor_mod_two_pow (a := 2 ^ j) (b := 2131099) (n := j)
    have hd := Nat.xor_div_two_pow (a := 2 ^ j) (b := 2131099) (n := j)
    rw [← he, Nat.mod_self, Nat.zero_xor, Nat.mod_eq_of_lt hlt] at hm
    rw [← he, Nat.div_self (by positivity), Nat.div_eq_of_lt hlt, Nat.xor_zero] at hd
    have heq := Nat.mod_add_div p (2 ^ j)
    rw [hm, hd, Nat.mul_one] at heq
    exact add_pow_not_prime j (heq ▸ hp)

end A335653

theorem OMA.solution : OMA.R_oeis_a335653_R1.H1 := A335653.no_prime_flip
