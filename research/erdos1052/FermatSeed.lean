import research.erdos1052.ForcedCoreCensus

/-!
# Additional forced primes from a divisor of the exponent seed

The unconditional fixed-core trace test is due to @edzhuang. If a divisor
of 2^a+1 is known, it supplies extra prime multiplicities throughout the trace.
Only the odd-prime capacity terminal is used for these enlarged products.
-/

namespace Erdos1052.ForcedCore

variable {a c K : ℕ} {S D : Finset ℕ}

theorem seedProduct_dvd (H : Completion a c S) (hD : D ⊆ S) (hK : K ∣ 2 ^ a + 1) :
    (K * sigma c) * shifts D ∣ 2 * (2 ^ a * c) * supportProd S := by
  rw [← H.balance]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hK (dvd_refl (sigma c)))
    (Finset.prod_dvd_prod_of_subset D S (fun q => 1 + q) hD)

private theorem rhs_pos (H : Completion a c S) :
    0 < 2 * (2 ^ a * c) * supportProd S := by
  have hc := H.core_pos
  have hS : 0 < supportProd S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  positivity

theorem seed_forced_prime (H : Completion a c S) (hD : D ⊆ S) (hK : K ∣ 2 ^ a + 1)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hc : ¬p ∣ c)
    (h : p ∣ (K * sigma c) * shifts D) : p ∈ S := by
  have hv := hp.factorization_pos_of_dvd (rhs_pos H).ne' (h.trans (seedProduct_dvd H hD hK))
  rw [odd_valuation H h2, Nat.factorization_eq_zero_of_not_dvd hc, zero_add] at hv
  split at hv <;> simp_all

theorem seed_odd_budget (H : Completion a c S) (hD : D ⊆ S) (hK : K ∣ 2 ^ a + 1)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ¬p ^ ((if p ∣ c then c.factorization p else 1) + 1) ∣ (K * sigma c) * shifts D := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization (rhs_pos H).ne').mp
    (h.trans (seedProduct_dvd H hD hK))
  rw [odd_valuation H h2] at hv
  by_cases hc : p ∣ c
  · have hS : p ∉ S := fun hm => (H.primes p hm).2 hc
    simp [hc, hS] at hv
  · simp only [hc, if_false, Nat.factorization_eq_zero_of_not_dvd hc, zero_add] at hv
    split at hv <;> omega

theorem check_seed_sound (H : Completion a c S) (hK : K ∣ 2 ^ a + 1) {trace : List ℕ}
    {p : ℕ} (h0 : p ≠ 0) (hD : D ⊆ S)
    (h : check c (K * sigma c) (c.factorization p) D trace p = true) : False := by
  induction trace generalizing D with
  | nil =>
    simp only [check, if_neg h0, Bool.and_eq_true, decide_eq_true_eq] at h
    exact seed_odd_budget H hD hK (trialPrime_sound h.1) h.2.1 h.2.2
  | cons q qs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, h2, hc, hdiv⟩, hnext⟩ := h
    exact ih (Finset.insert_subset (seed_forced_prime H hD hK (trialPrime_sound hq) h2 hc hdiv) hD) hnext

def fermatSeed (k : ℕ) : ℕ := 2 ^ (2 ^ k) + 1

theorem fermatSeed_dvd (k m : ℕ) : fermatSeed k ∣ 2 ^ (2 ^ k * (2 * m + 1)) + 1 := by
  have hh : Odd (2*m+1) := ⟨m, rfl⟩
  simpa only [fermatSeed, pow_mul, one_pow] using
    (hh.nat_add_dvd_pow_add_pow (x := (2:ℕ)^(2^k)) (y := 1))

def Certificate.seedAccepts (k : ℕ) (t : Certificate) : Bool :=
  decide (t.witness ≠ 0 ∧ t.factors.prod = t.core) && t.factors.all trialPrime &&
    check t.core (fermatSeed k * ∏ p ∈ t.factors.toFinset, (1 + p ^ t.factors.count p))
      (t.factors.count t.witness) ∅ t.trace t.witness

theorem Certificate.seed_no_completion {t : Certificate} {k m : ℕ} (ht : t.seedAccepts k = true)
    {S : Finset ℕ} (H : Completion (2 ^ k * (2*m+1)) t.core S) : False := by
  simp only [Certificate.seedAccepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨⟨hn, hprod⟩, hprimes⟩, h⟩ := ht
  have perm := Nat.primeFactorsList_unique hprod (fun p hp => trialPrime_sound (hprimes p hp))
  have hfin : t.factors.toFinset = t.core.primeFactors := by
    ext p
    simpa only [← Nat.toFinset_factors, List.mem_toFinset] using (perm.mem_iff (a := p))
  have hcount (p : ℕ) : t.factors.count p = t.core.factorization p := by
    rw [← Nat.primeFactorsList_count_eq]
    exact perm.count_eq p
  simp only [hfin, hcount] at h
  exact check_seed_sound H (fermatSeed_dvd k m) hn (Finset.empty_subset _) h

end Erdos1052.ForcedCore
