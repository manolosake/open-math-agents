import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Factors of the exponent in Erdős problem 1052

Write a for the exponent of 2 in a unitary perfect number n. Suppose that 5
is the only possible repeated odd prime of n, and that 5 does not divide a
when a is 2 modulo 4. Then 2^a + 1 is squarefree, and a is coprime to it.
For any d with a/d odd and d dividing a, a is also coprime to 2^d + 1.
When a is odd, each 2^d + 1 for d dividing a is a proper unitary divisor of n.

The hypotheses follow from the z=5, e=2 branch H1 of H2.R1. We use the
unitary-divisor product and divisibility lemmas from the merged Erdős 1052
reductions, and Mathlib's lifting-the-exponent identity.
-/

namespace Erdos1052.ExponentFactors

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq cop2 dvd_two_mul_of_src two_src le_fact_of_sq)

private theorem reduce_pow {m t : ℕ} (period : (2 : ZMod m) ^ t = 1) (a : ℕ) :
    (2 : ZMod m) ^ a = 2 ^ (a % t) := by
  calc
    _ = (2 : ZMod m) ^ (t * (a / t) + a % t) :=
      congrArg (fun k : ℕ => (2 : ZMod m) ^ k) (Nat.div_add_mod a t).symm
    _ = _ := by rw [pow_add, pow_mul, period, one_pow, one_mul]

theorem residue_of_twentyfive {a : ℕ} (hd : 25 ∣ 2 ^ a + 1) : a % 20 = 10 := by
  have period : (2 : ZMod 25) ^ 20 = 1 := by decide
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  rw [reduce_pow period] at hzero
  have residues : ∀ r : Fin 20, (2 : ZMod 25) ^ r.val + 1 = 0 → r.val = 10 := by
    decide +kernel
  exact residues ⟨_, Nat.mod_lt a (by decide)⟩ hzero

private theorem two_not_dvd {a : ℕ} (ha : a ≠ 0) : ¬2 ∣ 2 ^ a + 1 := by
  intro hd
  exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 ha)).mp hd)

theorem squarefree_two_pow_add_one {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrepeated : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 5)
    (hfive : padicValNat 2 n % 4 = 2 → ¬5 ∣ padicValNat 2 n) :
    Squarefree (2 ^ padicValNat 2 n + 1) := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have ha : padicValNat 2 n ≠ 0 := by
    rw [← fact2_eq]
    exact (Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
      (two_dvd_of_isUnitaryPerfect hn)).ne'
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  by_cases hp2 : p = 2
  · subst p
    exact two_not_dvd ha ((dvd_mul_right 2 2).trans hd)
  have hsrc : p ^ 2 ∣ 2 ^ padicValNat 2 n + 1 := by simpa only [pow_two] using hd
  have hdouble : p ^ 2 ∣ 2 * n := dvd_two_mul_of_src hn h2 (by
    rw [fact2_eq, Nat.add_comm 1]
    exact hsrc)
  have hpn : p ^ 2 ∣ n := ((cop2 hp hp2).pow_left 2).dvd_of_dvd_mul_left hdouble
  have hp5 := hrepeated p hp hp2 hpn
  subst p
  have hres := residue_of_twentyfive (by simpa using hsrc)
  exact hfive (by omega) (by omega)

/-- An odd prime shared by the exponent and the power sum repeats in the power sum. -/
theorem square_of_common_prime {x a p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpa : p ∣ a) (hpx : p ∣ x ^ a + 1) : p ^ 2 ∣ x ^ a + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, rfl⟩ := hpa
  rw [Nat.mul_comm p b, pow_mul] at hpx ⊢
  set v := x ^ b
  have hmod := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
  push_cast at hmod
  rw [ZMod.pow_card] at hmod
  have hv : p ∣ v + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hmod
  have hnv : ¬p ∣ v := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hv)
  have hodd := hp.odd_of_ne_two hp2
  have hlift : padicValNat p (v ^ p + 1) = padicValNat p (v + 1) + padicValNat p p := by
    simpa only [one_pow] using padicValNat.pow_add_pow hodd hv hnv hodd
  have h1 : 1 ≤ padicValNat p (v + 1) :=
    (padicValNat_dvd_iff_le (by positivity)).mp (by simpa using hv)
  have h2 : 1 ≤ padicValNat p p :=
    (padicValNat_dvd_iff_le hp.ne_zero).mp (by simp)
  apply (padicValNat_dvd_iff_le (by positivity)).mpr
  omega

theorem coprime_exponent {a : ℕ} (ha : a ≠ 0) (hs : Squarefree (2 ^ a + 1)) :
    a.Coprime (2 ^ a + 1) := by
  by_contra h
  obtain ⟨p, hp, hpa, hpow⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp2 : p ≠ 2 := fun e => two_not_dvd ha (e ▸ hpow)
  have hsq := square_of_common_prime hp hp2 hpa hpow
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa only [pow_two] using hsq)

/-- Every prime in the smaller power sum is unavailable as a factor of a. -/
theorem coprime_odd_quotient {a d j : ℕ} (h : a.Coprime (2 ^ a + 1))
    (he : a = d * j) (hj : Odd j) : a.Coprime (2 ^ d + 1) := by
  apply h.of_dvd_right
  rw [he, pow_mul]
  simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow (2 ^ d) 1

/-- Directly applicable with the repeated-prime and lower-bound assumptions of H1. -/
theorem branch_consequences {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (hlarge : 43 ≤ padicValNat 2 n)
    (hprimes : padicValNat 2 n % 4 = 2 →
      ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ padicValNat 2 n → 101 ≤ d) :
    Squarefree (2 ^ padicValNat 2 n + 1) ∧
    (padicValNat 2 n).Coprime (2 ^ padicValNat 2 n + 1) := by
  have hs := squarefree_two_pow_add_one hn (fun p hp hp2 hd => (hrep p).mp ⟨hp, hp2, hd⟩)
    (fun hr hd => (by decide : ¬101 ≤ 5) (hprimes hr 5 (by decide) (by decide) hd))
  exact ⟨hs, coprime_exponent (by omega) hs⟩

private theorem five_not_dvd_of_odd {d : ℕ} (hd : Odd d) : ¬5 ∣ 2 ^ d + 1 := by
  intro h
  have period : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hzero
  rw [reduce_pow period] at hzero
  have residues : ∀ r : Fin 4, (2 : ZMod 5) ^ r.val + 1 = 0 → r.val = 2 := by decide
  have hr : d % 4 = 2 := residues ⟨_, Nat.mod_lt d (by decide)⟩ hzero
  obtain ⟨k, hk⟩ := hd
  omega

/-- In the odd-exponent branch, every divisor d of a gives a proper unitary divisor of n. -/
theorem proper_unitary_of_odd_exponent {n d : ℕ} (hn : IsUnitaryPerfect n)
    (hrepeated : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 5)
    (ha : Odd (padicValNat 2 n)) (hd : d ∣ padicValNat 2 n) :
    2 ^ d + 1 ∈ properUnitaryDivisors n := by
  obtain ⟨j, he⟩ := hd
  have hod : Odd d ∧ Odd j := Nat.odd_mul.mp (he ▸ ha)
  have hsrc : 2 ^ d + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [he, pow_mul]
    simpa only [one_pow] using hod.2.nat_add_dvd_pow_add_pow (2 ^ d) 1
  have h2n := two_dvd_of_isUnitaryPerfect hn
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.2.ne'⟩
  have hdouble : 2 ^ d + 1 ∣ 2 * n := dvd_two_mul_of_src hn h2pf (by
    rw [fact2_eq, Nat.add_comm 1]
    exact hsrc)
  have h2 := two_not_dvd hod.1.pos.ne'
  have hodd : Odd (2 ^ d + 1) := Nat.not_even_iff_odd.mp (fun e => h2 (even_iff_two_dvd.mp e))
  have hdiv := hodd.coprime_two_right.dvd_of_dvd_mul_left hdouble
  have hlt : 2 ^ d + 1 < n := lt_of_le_of_ne (Nat.le_of_dvd hn.2 hdiv) (by
    intro e
    exact h2 (e ▸ h2n))
  have hm : 2 ^ d + 1 ∈ Finset.Ico 1 n :=
    Finset.mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le (2 ^ d)), hlt⟩
  unfold properUnitaryDivisors
  apply Finset.mem_filter.mpr
  refine ⟨hm, hdiv, ?_⟩
  by_contra h
  obtain ⟨p, hp, hpD, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hsq : p ^ 2 ∣ n := by
    simpa only [pow_two, Nat.div_mul_cancel hdiv] using Nat.mul_dvd_mul hpQ hpD
  have heq := hrepeated p hp (fun e => h2 (e ▸ hpD)) hsq
  exact five_not_dvd_of_odd hod.1 (heq ▸ hpD)

/-- A concrete simultaneous-factor exclusion above the small-prime sieve. -/
theorem excludes_10303_61819 {a : ℕ} (ha : Odd a) (hs : Squarefree (2 ^ a + 1))
    (hd : 10303 ∣ a) : ¬61819 ∣ a := by
  obtain ⟨j, hj⟩ := hd
  have hjodd : Odd j := (Nat.odd_mul.mp (hj ▸ ha)).2
  have hc := coprime_odd_quotient (coprime_exponent ha.pos.ne' hs) hj hjodd
  have hx : 61819 ∣ 2 ^ 10303 + 1 := by decide +kernel
  intro hq
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨61819, by norm_num, hq, hx⟩ hc

private theorem simple_exponent {n p : ℕ} (hn : n ≠ 0)
    (hrepeated : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 5)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd hn hpn
  have hsmall : ¬2 ≤ n.factorization p := fun h =>
    hp5 (hrepeated p hp hp2 ((hp.pow_dvd_iff_le_factorization hn).mpr h))
  omega

/-- The power of 2 already supplies 3. A second source would make 3 a repeated prime. -/
theorem no_second_source_of_three {n r : ℕ} (hn : IsUnitaryPerfect n)
    (hrepeated : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 5)
    (ha : Odd (padicValNat 2 n)) (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (h3r : 3 ∣ r + 1) : ¬r ∣ n := by
  intro hrn
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hrpf := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hre := simple_exponent hn.2.ne' hrepeated hr hr2 hr5 hrn
  have hthree := two_src hn h2pf hrpf hr2.symm (c := 3) (by
    rw [fact2_eq, Nat.add_comm 1]
    simpa only [one_pow] using ha.nat_add_dvd_pow_add_pow (2 : ℕ) 1) (by
    simpa only [hre, pow_one, Nat.add_comm 1] using h3r)
  have hsq : 3 ^ 2 ∣ n :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr
      (le_fact_of_sq hn.2.ne' Nat.prime_three (by decide) hthree)
  exact (by decide : 3 ≠ 5) (hrepeated 3 Nat.prime_three (by decide) hsq)

/-- 61819 divides 2^10303+1, and its successor is divisible by the forbidden prime 11. -/
theorem excludes_10303 {n : ℕ} (hn : IsUnitaryPerfect n)
    (hrepeated : ∀ p : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p = 5)
    (ha : Odd (padicValNat 2 n)) : ¬10303 ∣ padicValNat 2 n := by
  intro hd
  have hu := proper_unitary_of_odd_exponent hn hrepeated ha hd
  unfold properUnitaryDivisors at hu
  have hdn : 2 ^ 10303 + 1 ∣ n := (Finset.mem_filter.mp hu).2.1
  have hq : 61819 ∣ n := (by decide +kernel : 61819 ∣ 2 ^ 10303 + 1).trans hdn
  have hprime : Nat.Prime 61819 := by norm_num
  have hqe := simple_exponent hn.2.ne' hrepeated hprime (by decide) (by decide) hq
  have hqpf := Nat.mem_primeFactors.mpr ⟨hprime, hq, hn.2.ne'⟩
  have h11 : 11 ∣ 2 * n := dvd_two_mul_of_src hn hqpf (by rw [hqe]; decide)
  exact no_second_source_of_three hn hrepeated ha (r := 11) (by decide) (by decide)
    (by decide) (by decide) ((by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left h11)

end Erdos1052.ExponentFactors
