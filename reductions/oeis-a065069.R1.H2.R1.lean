import OMAReductions.R_oeis_a065069_R1

/-!
A065069 tests the minimality of 41 nonsquarefree Fibonacci indices. It suffices
to test their 77 maximal proper divisors under divisibility. Seventeen are
settled outright. For the others, taking a gcd against the square of 21206!
sieves every prime up to the greatest proposed index.
Source: https://oeis.org/A065069
Credit: @manolosake
-/

namespace OMA.R_oeis_a065069_R1_H2_R1

private theorem maximal_cover :
    ∀ n ∈ ([
      6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979,
      1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378, 4556, 4753, 4970, 5513,
      6394, 7868, 8841, 9453, 10712, 12403, 13508, 13546, 15051, 16256, 17030, 17267,
      18023, 18721, 19503, 20827, 21206] : List ℕ), ∀ p ∈ n.primeFactors, ∃ d ∈ ([
      15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51,
      55, 58, 68, 69, 70, 73, 79, 87, 89, 99, 104, 113,
      118, 128, 130, 149, 157, 164, 172, 183, 193, 203, 233, 268,
      269, 278, 305, 353, 376, 398, 410, 411, 477, 519, 557, 679,
      710, 824, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1711,
      1773, 2189, 2278, 2485, 2947, 3151, 3197, 3406, 3934, 5017, 5356, 6501,
      6754, 6773, 8128, 8515, 10603] : List ℕ), n / p ∣ d := by
  decide +kernel

private theorem cases_of_maximal :
    ∀ d ∈ ([
      15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51,
      55, 58, 68, 69, 70, 73, 79, 87, 89, 99, 104, 113,
      118, 128, 130, 149, 157, 164, 172, 183, 193, 203, 233, 268,
      269, 278, 305, 353, 376, 398, 410, 411, 477, 519, 557, 679,
      710, 824, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1711,
      1773, 2189, 2278, 2485, 2947, 3151, 3197, 3406, 3934, 5017, 5356, 6501,
      6754, 6773, 8128, 8515, 10603] : List ℕ), d ∈ ([
      15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51,
      55, 58, 68, 69, 70] : List ℕ) ∨ d ∈ ([
      73, 79, 87, 89, 99, 104, 113, 118, 128, 130, 149, 157,
      164, 172, 183, 193, 203, 233, 268, 269, 278, 305, 353, 376,
      398, 410, 411, 477, 519, 557, 679, 710, 824, 922, 946, 981,
      994, 1042, 1124, 1228, 1263, 1310, 1711, 1773, 2189, 2278, 2485, 2947,
      3151, 3197, 3406, 3934, 5017, 5356, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ) := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 32768 in
private theorem small_squarefree : ∀ d ∈ ([
      15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51,
      55, 58, 68, 69, 70] : List ℕ), Squarefree (Nat.fib d) := by
  rw [Nat.fib_eq_fastFib]
  decide +kernel

private theorem covers_divisor (n k : ℕ) (hn : 0 < n) (hk : k ∣ n) (hne : k ≠ n) :
    ∃ p ∈ n.primeFactors, k ∣ n / p := by
  obtain ⟨t, ht⟩ := hk
  have ht1 : t ≠ 1 := by rintro rfl; simp_all
  have hp := Nat.minFac_prime ht1
  have hdiv := Nat.minFac_dvd t
  have htn : t ∣ n := by rw [ht]; exact dvd_mul_left t k
  refine ⟨t.minFac, Nat.mem_primeFactors.mpr ⟨hp, hdiv.trans htn, hn.ne'⟩, ?_⟩
  obtain ⟨z, hz⟩ := hdiv
  refine ⟨z, ?_⟩
  rw [ht, show k * t = (k * z) * t.minFac by
    calc k * t = k * (t.minFac * z) := congrArg (k * ·) hz
         _ = _ := by ring, Nat.mul_div_cancel _ hp.pos]

/-- The finite gcd certificates bound the repeated prime divisors in every tested Fibonacci number. -/
def H1 : Prop :=
  ∀ d ∈ ([
      15, 19, 20, 21, 27, 28, 31, 37, 44, 46, 49, 51,
      55, 58, 68, 69, 70, 73, 79, 87, 89, 99, 104, 113,
      118, 128, 130, 149, 157, 164, 172, 183, 193, 203, 233, 268,
      269, 278, 305, 353, 376, 398, 410, 411, 477, 519, 557, 679,
      710, 824, 922, 946, 981, 994, 1042, 1124, 1228, 1263, 1310, 1711,
      1773, 2189, 2278, 2485, 2947, 3151, 3197, 3406, 3934, 5017, 5356, 6501,
      6754, 6773, 8128, 8515, 10603] : List ℕ), Squarefree ((Nat.fib d).gcd (Nat.factorial 21206 ^ 2))

/-- Only large squares in these remaining maximal terms can obstruct minimality. -/
def H2 : Prop :=
  ∀ d ∈ ([
      73, 79, 87, 89, 99, 104, 113, 118, 128, 130, 149, 157,
      164, 172, 183, 193, 203, 233, 268, 269, 278, 305, 353, 376,
      398, 410, 411, 477, 519, 557, 679, 710, 824, 922, 946, 981,
      994, 1042, 1124, 1228, 1263, 1310, 1711, 1773, 2189, 2278, 2485, 2947,
      3151, 3197, 3406, 3934, 5017, 5356, 6501, 6754, 6773, 8128, 8515, 10603] : List ℕ), ∀ p : ℕ, p.Prime → 21206 < p → ¬ p * p ∣ Nat.fib d

theorem main : H1 → H2 → OMA.R_oeis_a065069_R1.H2 := by
  intro sieve large n hn k hk hne
  have hn' : n ∈ ([
      6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979,
      1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378, 4556, 4753, 4970, 5513,
      6394, 7868, 8841, 9453, 10712, 12403, 13508, 13546, 15051, 16256, 17030, 17267,
      18023, 18721, 19503, 20827, 21206] : List ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hn
  have hpos : 0 < n := (show ∀ x ∈ ([
      6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979,
      1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378, 4556, 4753, 4970, 5513,
      6394, 7868, 8841, 9453, 10712, 12403, 13508, 13546, 15051, 16256, 17030, 17267,
      18023, 18721, 19503, 20827, 21206] : List ℕ), 0 < x by decide +kernel) n hn'
  obtain ⟨q, hq, hkn⟩ := covers_divisor n k hpos hk hne
  obtain ⟨d, hd, hmd⟩ := maximal_cover n hn' q hq
  have hfd : Nat.fib k ∣ Nat.fib d := Nat.fib_dvd k d (hkn.trans hmd)
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p prime bad
  have h := bad.trans hfd
  obtain easy | hard := cases_of_maximal d hd
  · exact Nat.squarefree_iff_prime_squarefree.mp (small_squarefree d easy) p prime h
  · by_cases hp : p ≤ 21206
    · have fac := Nat.dvd_factorial prime.pos hp
      have h₂ : p * p ∣ Nat.factorial 21206 ^ 2 := by simpa only [pow_two] using mul_dvd_mul fac fac
      exact Nat.squarefree_iff_prime_squarefree.mp (sieve d hd) p prime (Nat.dvd_gcd h h₂)
    · exact large d hard p prime (by omega) h

end OMA.R_oeis_a065069_R1_H2_R1
