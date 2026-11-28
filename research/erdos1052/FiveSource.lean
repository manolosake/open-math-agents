import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# The single source of a factor of five

Suppose 3 is the only possible repeated odd prime in a unitary perfect
number. At most one prime divisor can be 4 modulo 5. Two such primes would
each contribute a factor of 5 to the unitary-divisor product. For odd
a = v₂(n), this forbids simultaneous divisors of a, since every odd prime
factor of 2^d + 1 for d dividing a has to divide n.

This applies in particular to the exponent-eleven H1 branch of Erdős
problem 1052. The product and multiple-source lemmas are from the merged
Erdős 1052 reductions.
-/

namespace Erdos1052.FiveSource

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq cop2 dvd_two_mul_of_src two_src)

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0)
    (hrep : ∀ r : ℕ, r.Prime → r ≠ 2 → r ^ 2 ∣ n → r = 3)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hsmall : ¬2 ≤ n.factorization p := fun h =>
    hp3 (hrep p hp hp2 ((hp.pow_dvd_iff_le_factorization hn).mpr h))
  omega

theorem unique_four_mod_five {n q r : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hq : q.Prime) (hr : r.Prime) (hq5 : q % 5 = 4) (hr5 : r % 5 = 4)
    (hqn : q ∣ n) (hrn : r ∣ n) : q = r := by
  by_contra hne
  have hqpf := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hrpf := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have heq := exponent_one hn.2.ne' hrep hq (by omega) (by omega) hqn
  have her := exponent_one hn.2.ne' hrep hr (by omega) (by omega) hrn
  have h25 := two_src hn hqpf hrpf hne (c := 5) (by rw [heq, pow_one]; omega)
    (by rw [her, pow_one]; omega)
  have hsq : 5 ^ 2 ∣ n := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25
  exact (by decide : 5 ≠ 3) (hrep 5 (by decide) (by decide) hsq)

/-- The branch with odd a and 3-exponent eleven has exactly one prime in this residue class. -/
theorem exists_unique_four_mod_five {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) (h3 : n.factorization 3 = 11) (h5 : 5 ∣ n) :
    ∃! q : ℕ, q.Prime ∧ q ∣ n ∧ q % 5 = 4 := by
  have hprod : 5 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact h5.mul_left 2
  obtain ⟨q, hqpf, hsrc⟩ := (Prime.dvd_finsetProd_iff (by decide : Nat.Prime 5).prime _).mp hprod
  have hq := Nat.prime_of_mem_primeFactors hqpf
  have hqn := Nat.dvd_of_mem_primeFactors hqpf
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := ha
    rw [fact2_eq, hk] at hsrc
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hsrc
    push_cast at hz
    rw [pow_succ, Nat.mul_comm 2 k, pow_mul] at hz
    exact (by decide : ∀ y : ZMod 5, 1 + y ^ 2 * 2 ≠ 0) _ hz
  have hq3 : q ≠ 3 := by
    rintro rfl
    rw [h3] at hsrc
    exact (by decide : ¬5 ∣ 1 + 3 ^ 11) hsrc
  rw [exponent_one hn.2.ne' hrep hq hq2 hq3 hqn, pow_one] at hsrc
  have hq5 : q % 5 = 4 := by omega
  refine ⟨q, ⟨hq, hqn, hq5⟩, ?_⟩
  rintro r ⟨hr, hrn, hr5⟩
  exact unique_four_mod_five hn hrep hr hq hr5 hq5 hrn hqn

/-- A prime 24 modulo 25 would supply two factors of 5 by itself. -/
theorem no_twentyfour_mod_twentyfive {n q : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (hq : q.Prime) (hq25 : q % 25 = 24) : ¬q ∣ n := by
  intro hqn
  have hqpf := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hqe := exponent_one hn.2.ne' hrep hq (by omega) (by omega) hqn
  have h25 : 25 ∣ 2 * n := dvd_two_mul_of_src hn hqpf (by rw [hqe, pow_one]; omega)
  have hsq : 5 ^ 2 ∣ n := (by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25
  exact (by decide : 5 ≠ 3) (hrep 5 (by decide) (by decide) hsq)

theorem prime_from_odd_divisor {n d q : ℕ} (hn : IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hd : d ∣ padicValNat 2 n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqd : q ∣ 2 ^ d + 1) : q ∣ n := by
  obtain ⟨j, he⟩ := hd
  have hj : Odd j := (Nat.odd_mul.mp (he ▸ ha)).2
  have hsrc : 2 ^ d + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he, pow_mul]
    simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow (2 ^ d) 1
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  apply (cop2 hq hq2).dvd_of_dvd_mul_left
  apply dvd_two_mul_of_src hn h2pf
  rw [fact2_eq, Nat.add_comm 1]
  exact hqd.trans hsrc

theorem forced_witnesses_equal {n d e q r : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) (hd : d ∣ padicValNat 2 n) (he : e ∣ padicValNat 2 n)
    (hq : q.Prime) (hr : r.Prime) (hq5 : q % 5 = 4) (hr5 : r % 5 = 4)
    (hqd : q ∣ 2 ^ d + 1) (hre : r ∣ 2 ^ e + 1) : q = r :=
  unique_four_mod_five hn hrep hq hr hq5 hr5
    (prime_from_odd_divisor hn ha hd hq (by omega) hqd)
    (prime_from_odd_divisor hn ha he hr (by omega) hre)

theorem prime_nineteen_mod_forty {q : ℕ} (hq : q.Prime) (hm : q % 40 = 19) :
    q ∣ 2 ^ (q / 2) + 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hnz : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hns : ¬IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq2]
    omega
  have hx := (ZMod.pow_div_two_eq_neg_one_or_one q hnz).resolve_left
    (fun h => hns ((ZMod.euler_criterion q hnz).mpr h))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hx]
  simp

theorem unique_halves {n q r : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) (hq : q.Prime) (hr : r.Prime)
    (hq40 : q % 40 = 19) (hr40 : r % 40 = 19)
    (hd : q / 2 ∣ padicValNat 2 n) (he : r / 2 ∣ padicValNat 2 n) : q = r :=
  forced_witnesses_equal hn hrep ha hd he hq hr (by omega) (by omega)
    (prime_nineteen_mod_forty hq hq40) (prime_nineteen_mod_forty hr hr40)

/-- Primes 99 modulo 200 give forbidden exponent divisors without a second witness. -/
theorem forbidden_half {n q : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) (hq : q.Prime) (hq200 : q % 200 = 99) :
    ¬q / 2 ∣ padicValNat 2 n := by
  intro hd
  have hqd := prime_nineteen_mod_forty hq (by omega)
  exact no_twentyfour_mod_twentyfive hn hrep hq (by omega)
    (prime_from_odd_divisor hn ha hd hq (by omega) hqd)

/-- The prime 21499 dividing 2^3583+1 rules out all odd multiples of 3583. -/
theorem excludes_3583 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) : ¬3583 ∣ padicValNat 2 n := by
  intro hd
  have hp : Nat.Prime 21499 := by norm_num
  have hqn := prime_from_odd_divisor hn ha hd hp (by decide)
    (by decide +kernel : 21499 ∣ 2 ^ 3583 + 1)
  exact no_twentyfour_mod_twentyfive hn hrep hp (by decide) hqn

/-- Pairs (d,q) in which q is a prime divisor of 2^d+1 congruent to 4 modulo 5. -/
def witnesses : Fin 9 → ℕ × ℕ :=
  ![(9, 19), (8101, 145819), (10303, 61819), (15061, 873539), (19417, 466009),
    (25819, 568019), (42703, 256219), (44701, 804619), (46723, 280339)]

private theorem certificates : ∀ i : Fin 9, (witnesses i).2.Prime ∧
    (witnesses i).2 % 5 = 4 ∧ (witnesses i).2 ∣ 2 ^ (witnesses i).1 + 1 := by
  intro i
  fin_cases i <;> exact ⟨by norm_num [witnesses], by decide +kernel, by decide +kernel⟩

private theorem different_witnesses : ∀ i j : Fin 9,
    (witnesses i).2 = (witnesses j).2 → i = j := by decide +kernel

/-- At most one of the nine listed exponents divides the odd 2-adic exponent of n. -/
theorem incompatible_divisors {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 3)
    (ha : Odd (padicValNat 2 n)) (i j : Fin 9)
    (hi : (witnesses i).1 ∣ padicValNat 2 n) (hj : (witnesses j).1 ∣ padicValNat 2 n) :
    i = j := by
  obtain ⟨hp, hp5, hpow⟩ := certificates i
  obtain ⟨hr, hr5, hrow⟩ := certificates j
  exact different_witnesses i j (forced_witnesses_equal hn hrep ha hi hj hp hr hp5 hr5 hpow hrow)

/-- A witness for the exponent-only conditions in H1. -/
def sample : ℕ := 505855578388658980801321922796527589

private def largePrimes : List ℕ := [8101, 10303, 15061, 19417, 25819, 42703, 44701, 46723]

private theorem large_prime {p : ℕ} (h : p ∈ largePrimes) : p.Prime ∧ 1000 < p := by
  simp [largePrimes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem sample_mod {d : ℕ} (hd : d ≤ 1000) (h9 : ¬d ∣ 9) :
    sample % (2 * d) ≠ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · decide +kernel
  intro h
  have hds : d ∣ sample := Nat.dvd_of_mod_eq_zero (by
    rw [← Nat.mod_mod_of_dvd sample (dvd_mul_left d 2), h, Nat.mod_self])
  have hc : d.Coprime largePrimes.prod := Nat.coprime_list_prod_right_iff.mpr (by
    intro p hp
    obtain ⟨hprime, hbig⟩ := large_prime hp
    apply ((hprime.coprime_iff_not_dvd).mpr ?_).symm
    intro hpd
    have := Nat.le_of_dvd hdpos hpd
    omega)
  rw [show sample = 9 * largePrimes.prod by decide +kernel] at hds
  exact h9 (hc.dvd_of_dvd_mul_right hds)

/-- The exponent passes the modular and multiplicity conditions while containing all nine divisors. -/
theorem sample_arithmetic :
    1000 ^ 6 < sample ∧ sample % 2 = 1 ∧
    (∀ d : ℕ, d ≤ 1000 → ¬d ∣ 9 → sample % (2 * d) ≠ d) ∧
    (sample.primeFactorsList.filter (fun p => p % 3 = 0)).length +
      (sample.primeFactorsList.filter (fun p => p % 3 = 2)).length = 2 ∧
    (¬∀ p ∈ sample.primeFactors, p ≤ 1000 ∧ p % 3 ≠ 1) ∧
    (∀ i : Fin 9, (witnesses i).1 ∣ sample) := by
  have hfac : (3 :: 3 :: largePrimes).Perm sample.primeFactorsList :=
    Nat.primeFactorsList_unique (by decide +kernel) (by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · decide
      rcases List.mem_cons.mp hp with rfl | hp
      · decide
      exact (large_prime hp).1)
  refine ⟨by decide +kernel, by decide +kernel, fun _ => sample_mod, ?_, ?_, by decide +kernel⟩
  · rw [← (hfac.filter (fun p : ℕ => decide (p % 3 = 0))).length_eq,
        ← (hfac.filter (fun p : ℕ => decide (p % 3 = 2))).length_eq]
    decide +kernel
  · intro h
    have hmem : 8101 ∈ sample.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, by decide +kernel, by decide +kernel⟩
    exact (by decide : ¬8101 ≤ 1000) (h 8101 hmem).1

end Erdos1052.FiveSource
