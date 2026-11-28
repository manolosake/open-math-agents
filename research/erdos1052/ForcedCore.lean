import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-!
# Forced odd primes in a unitary-perfect completion

The forced-closure experiment and its finite census were proposed by @edzhuang
(Left to Solve note 196941). The factorization of the unitary divisor sum used
below is @Progren's `sigma_power_two_times`. The soundness proof and finite
certificate construction are by @manolosake.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

/-- Unitary divisor sum. -/
def sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)

def shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)

def supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q

/-- The hypotheses retained from an actual balanced completion. -/
structure Completion (a c : ℕ) (S : Finset ℕ) : Prop where
  core_pos : 0 < c
  primes : ∀ p ∈ S, p.Prime ∧ ¬p ∣ c
  balance : (2 ^ a + 1) * sigma c * shifts S = 2 * (2 ^ a * c) * supportProd S

theorem completion_of_balance {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2 ^ a * c)
    (hb : sigma (2 ^ a * c) * shifts S = 2 * (2 ^ a * c) * supportProd S) :
    Completion a c S := by
  refine ⟨hc.pos, fun p hp => ⟨(hS p hp).1, fun h => (hS p hp).2 (dvd_mul_of_dvd_right h _)⟩, ?_⟩
  unfold sigma at hb ⊢
  rwa [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times ha hc] at hb

variable {a c : ℕ} {S D : Finset ℕ}

theorem forcedProduct_dvd (H : Completion a c S) (hD : D ⊆ S) :
    sigma c * shifts D ∣ 2 * (2 ^ a * c) * supportProd S := by
  rw [← H.balance, mul_assoc]
  apply dvd_mul_of_dvd_right
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset D S (fun q => 1 + q) hD)

private theorem two_power_factorization (a p : ℕ) (hp : p ≠ 2) :
    (2 ^ a).factorization p = 0 := by
  simp [Nat.prime_two.factorization_pow, Ne.symm hp]

/-- At any odd prime the right-hand side contains the core valuation and at
most one extra factor, present precisely when the prime belongs to the support. -/
theorem odd_valuation (H : Completion a c S) {p : ℕ} (h2 : p ≠ 2) :
    (2 * (2 ^ a * c) * supportProd S).factorization p =
      c.factorization p + if p ∈ S then 1 else 0 := by
  have hn : supportProd S ≠ 0 := (Finset.prod_pos fun q hq => (H.primes q hq).1.pos).ne'
  have hc := H.core_pos.ne'
  have hz : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hprod : (supportProd S).factorization p = if p ∈ S then 1 else 0 := by
    unfold supportProd
    rw [Nat.factorization_prod_apply (fun q hq => (H.primes q hq).1.ne_zero)]
    calc
      ∑ q ∈ S, q.factorization p = ∑ q ∈ S, (if q = p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(H.primes q hq).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero hz hc)) hn,
    Nat.factorization_mul (by decide) (mul_ne_zero hz hc), Nat.factorization_mul hz hc]
  simp only [Finsupp.add_apply, two_power_factorization a p h2, hprod,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm h2), zero_add]

private theorem rhs_ne_zero (H : Completion a c S) :
    2 * (2 ^ a * c) * supportProd S ≠ 0 := by
  have hc := H.core_pos
  have hS : 0 < supportProd S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  positivity

/-- An odd prime outside the core which divides a forced product must be in S. -/
theorem forced_prime (H : Completion a c S) (hD : D ⊆ S) {p : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) (hc : ¬p ∣ c) (h : p ∣ sigma c * shifts D) : p ∈ S := by
  have hval := hp.factorization_pos_of_dvd (rhs_ne_zero H) (h.trans (forcedProduct_dvd H hD))
  rw [odd_valuation H h2, Nat.factorization_eq_zero_of_not_dvd hc, zero_add] at hval
  split at hval <;> simp_all

/-- Capacity for an odd prime outside the core is one; for a divisor of the
core it is exactly its core valuation. -/
theorem odd_budget (H : Completion a c S) (hD : D ⊆ S) {p : ℕ}
    (hp : p.Prime) (h2 : p ≠ 2) :
    ¬p ^ ((if p ∣ c then c.factorization p else 1) + 1) ∣ sigma c * shifts D := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization (rhs_ne_zero H)).mp
    (h.trans (forcedProduct_dvd H hD))
  rw [odd_valuation H h2] at hv
  by_cases hc : p ∣ c
  · have hS : p ∉ S := fun hm => (H.primes p hm).2 hc
    simp [hc, hS] at hv
  · simp only [hc, if_false, Nat.factorization_eq_zero_of_not_dvd hc, zero_add] at hv
    split at hv <;> omega

/-- The residual abundancy ratio is strictly above one at every forced subset. -/
theorem strict_ratio (H : Completion a c S) (hD : D ⊆ S) :
    sigma c * shifts D < 2 * c * supportProd D := by
  let T := S \ D
  have hs : shifts T * shifts D = shifts S := Finset.prod_sdiff hD
  have hp : supportProd T * supportProd D = supportProd S := Finset.prod_sdiff hD
  have hle : supportProd T ≤ shifts T := Finset.prod_le_prod' fun q _ => by omega
  have hpos : 0 < shifts T := Finset.prod_pos fun q _ => by omega
  have hF : 0 < sigma c * shifts D := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have balance :
      (2 ^ a + 1) * (sigma c * shifts D) * shifts T =
        2 ^ a * (2 * c * supportProd D) * supportProd T := by
    calc
      _ = (2 ^ a + 1) * sigma c * (shifts T * shifts D) := by ring
      _ = 2 * (2 ^ a * c) * supportProd S := hs ▸ H.balance
      _ = _ := by rw [← hp]; ring
  by_contra! hbad
  have contra : 2 ^ a * (2 * c * supportProd D) * supportProd T <
      (2 ^ a + 1) * (sigma c * shifts D) * shifts T := by
    calc
      _ ≤ 2 ^ a * (sigma c * shifts D) * shifts T :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hbad) hle
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hF) hpos
  omega

/-- Trial division up to a power of two near the square root. The extra
comparison makes soundness independent of the chosen upper bound. -/
def trialPrime (n : ℕ) : Bool :=
  let b := 2 ^ (n.log2 / 2 + 1)
  decide (2 ≤ n ∧ n < (b + 1) ^ 2) &&
    (List.range (b - 1)).all (fun i => decide (¬(i + 2) ∣ n))

theorem trialPrime_sound {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  let b := 2 ^ (n.log2 / 2 + 1)
  change (decide (2 ≤ n ∧ n < (b + 1) ^ 2) && _) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, fun m hm hmn => ?_⟩
  have hb : n.sqrt < b + 1 := Nat.sqrt_lt'.mpr h.1.2
  have hi : m - 2 < b - 1 := by omega
  simpa [Nat.sub_add_cancel hm] using h.2 (m - 2) hi

/-- A trace instructs the checker to adjoin odd primes outside the core. A
zero terminal witness selects the strict ratio; a prime selects its capacity. -/
def check (c k valuation : ℕ) (D : Finset ℕ) (trace : List ℕ) (p : ℕ) : Bool :=
  match trace with
  | [] => if p = 0 then decide (2 * c * supportProd D ≤ k * shifts D)
      else trialPrime p && decide (p ≠ 2 ∧ p ^ ((if p ∣ c then valuation else 1) + 1) ∣ k * shifts D)
  | q :: qs => trialPrime q && decide (q ≠ 2 ∧ ¬q ∣ c ∧ q ∣ k * shifts D) &&
      check c k valuation (insert q D) qs p

/-- Every accepted trace gives a contradiction for every exponent and balanced
completion. Repeated list entries contribute only once to the finite subset. -/
theorem check_sound (H : Completion a c S) {trace : List ℕ} {p : ℕ} (hD : D ⊆ S)
    (h : check c (sigma c) (c.factorization p) D trace p = true) : False := by
  induction trace generalizing D with
  | nil =>
    by_cases h0 : p = 0
    · simp [check, h0] at h
      exact (Nat.not_le_of_lt (strict_ratio H hD)) h
    · simp only [check, if_neg h0, Bool.and_eq_true, decide_eq_true_eq] at h
      exact odd_budget H hD (trialPrime_sound h.1) h.2.1 h.2.2
  | cons q qs ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, h2, hc, hdiv⟩, hnext⟩ := h
    exact ih (Finset.insert_subset (forced_prime H hD (trialPrime_sound hq) h2 hc hdiv) hD) hnext

/-- The supplied prime factors include repetitions. Products and counts
check the original unitary divisor sum without factoring large literals. -/
structure Certificate where
  core : ℕ
  factors : List ℕ
  trace : List ℕ
  witness : ℕ
deriving Repr

def Certificate.accepts (t : Certificate) : Bool :=
  decide (t.factors.prod = t.core) && t.factors.all trialPrime &&
    check t.core (∏ p ∈ t.factors.toFinset, (1 + p ^ t.factors.count p))
      (t.factors.count t.witness) ∅ t.trace t.witness

theorem Certificate.no_completion {t : Certificate} (ht : t.accepts = true)
    {a : ℕ} {S : Finset ℕ} (H : Completion a t.core S) : False := by
  simp only [Certificate.accepts, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨hprod, hprimes⟩, h⟩ := ht
  have perm := Nat.primeFactorsList_unique hprod (fun p hp => trialPrime_sound (hprimes p hp))
  have hfin : t.factors.toFinset = t.core.primeFactors := by
    ext p
    simpa only [← Nat.toFinset_factors, List.mem_toFinset] using (perm.mem_iff (a := p))
  have hcount (p : ℕ) : t.factors.count p = t.core.factorization p := by
    rw [← Nat.primeFactorsList_count_eq]
    exact perm.count_eq p
  simp only [hfin, hcount] at h
  exact check_sound H (Finset.empty_subset _) h

end Erdos1052.ForcedCore
