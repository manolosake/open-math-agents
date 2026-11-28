import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# A repeated prime with two odd valuation contributions

For a unitary perfect n prime to 3, write a for its exponent of 2. If 8 divides a,
the balance identity produces an odd prime z at least 257, congruent to 65 modulo
96, whose square divides n. The factor 2^a+1 and a factor from a distinct odd
prime q of n both supply z to odd exponent. The conclusion also records a
congruence for each higher power of 2 dividing a.

This sharpens the necessary source conditions in @adammcarter's merged H3.R1
and H4.R1 reductions of Erdős #1052. We use their product identity and their
modulo-3 lemmas. The congruence argument uses Mathlib's Fermat-factor and
quadratic-residue lemmas.
-/

namespace Erdos1052.OddSources

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src pmod_two_even pmod_two_odd pmod_one)

/-- Some prime congruent to 2 modulo 3 occurs with odd multiplicity. -/
theorem odd_factor_two_mod_three {M : ℕ} (hM : M%3=2) :
    ∃ z ∈ M.primeFactors, z%3=2 ∧ Odd (M.factorization z) := by
  by_contra! hn
  have hM0 : M≠0 := by omega
  have h3 : ¬ 3 ∣ M := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hall : ∀ z ∈ M.primeFactors, z^M.factorization z ≡ 1 [MOD 3] := by
    intro z hz
    have hz0 : z%3 ≠ 0 := fun he => h3 ((Nat.dvd_of_mod_eq_zero he).trans (Nat.dvd_of_mem_primeFactors hz))
    by_cases hz2 : z%3=2
    · have he : M.factorization z%2=0 := by
        by_contra! ho
        exact hn z hz hz2 (Nat.odd_iff.mpr (by omega))
      exact pmod_two_even hz2 he
    · exact pmod_one (by omega : z%3=1)
  have h := Nat.ModEq.prod_one hall
  rw [prod_primeFactors_pow_self hM0] at h
  change M%3 = 1 at h
  omega

/-- If 2^t divides a and t ≥ 2, every odd prime divisor of 2^a+1 is 1 modulo
    2^(t+2). After the first order argument, 2 is a square modulo that prime. -/
theorem modulus_of_dyadic {t a z : ℕ} (ht : 2≤t) (ha : 2^t ∣ a) (hz : z.Prime)
    (hz2 : z≠2) (hd : z ∣ 2^a+1) : 2^(t+2) ∣ z-1 := by
  obtain ⟨b, hab⟩ := ha
  have hfirst : z ∣ (2^b)^(2^t)+1 := by
    simpa only [← pow_mul, Nat.mul_comm b (2^t), ← hab] using hd
  obtain ⟨u, hu⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hfirst
  have h8div : 8 ∣ 2^(t+1) := pow_dvd_pow (2 : ℕ) (show 3≤t+1 by omega)
  obtain ⟨v,hv⟩ := h8div
  have hz8 : z%8=1 := by
    rw [hu,hv,show u*(8*v)=8*(u*v) by ring]
    omega
  let : Fact z.Prime := ⟨hz⟩
  obtain ⟨c,hc⟩ := (ZMod.exists_sq_eq_two_iff hz2).mpr (Or.inl hz8)
  have hdZ := (ZMod.natCast_eq_zero_iff (2^a+1) z).mpr hd
  push_cast at hdZ
  have hsecond : z ∣ (c.val^b)^(2^(t+1))+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    have hx : b*2^(t+1)=2*a := by rw [hab,pow_succ]; ring
    rw [ZMod.natCast_zmod_val,← pow_mul,hx,pow_mul,sq,←hc]
    exact hdZ
  obtain ⟨w,hw⟩ := Nat.pow_pow_add_primeFactors_one_lt hz hz2 hsecond
  refine ⟨w, ?_⟩
  rw [hw, Nat.add_sub_cancel, Nat.mul_comm]

theorem modulus_of_eight {a z : ℕ} (ha : 8 ∣ a) (hz : z.Prime)
    (hz2 : z≠2) (hd : z ∣ 2^a+1) : 32 ∣ z-1 :=
  modulus_of_dyadic (t := 3) (by decide) ha hz hz2 hd

/-- Odd multiplicity at the factor supplied by 2 forces odd multiplicity at
    a different source if the total multiplicity is even. -/
theorem second_source_of_odd {n a z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (hz : z.Prime) (hz2 : z≠2)
    (he : Even (n.factorization z)) (ho : Odd ((2^a+1).factorization z)) :
    ∃ q ∈ n.primeFactors, q≠2 ∧ q≠z ∧
      Odd ((1+q^n.factorization q).factorization z) := by
  have hn0 : n≠0 := hn.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  let B := n.primeFactors.erase 2
  let f := fun q : ℕ => 1+q^n.factorization q
  let R := ∏ q ∈ B, f q
  have hf : ∀ q ∈ B, f q ≠ 0 := by intro q _; dsimp [f]; omega
  have hR : R≠0 := Finset.prod_ne_zero_iff.mpr hf
  have hM : (2 : ℕ)^a+1 ≠ 0 := Nat.succ_ne_zero _
  have hnot2 : ¬ z ∣ 2 := fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  have hE := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2pf] at hE
  have E : (2^a+1)*R = 2*n := by
    simpa only [R,B,f, fact2_eq, ←ha, Nat.add_comm 1 (2^a)] using hE
  have hval := congrArg (fun x : ℕ => x.factorization z) E
  change ((2^a+1)*R).factorization z=(2*n).factorization z at hval
  rw [Nat.factorization_mul hM hR, Nat.factorization_mul (by decide : 2≠0) hn0,
      Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add] at hval
  have hoddR : Odd (R.factorization z) := by
    obtain ⟨u,hu⟩ := he
    obtain ⟨v,hv⟩ := ho
    exact Nat.odd_iff.mpr (by omega)
  have hs : R.factorization z = ∑ q ∈ B, (f q).factorization z := by
    dsimp only [R]
    rw [Nat.factorization_prod hf, Finset.sum_apply']
  have hex : ∃ q ∈ B, Odd ((f q).factorization z) := by
    by_contra! h
    have hall : ∀ q ∈ B, (f q).factorization z ≡ 0 [MOD 2] := by
      intro q hq
      change (f q).factorization z%2=0
      by_contra! ho
      exact h q hq (Nat.odd_iff.mpr (by omega))
    have hzero := Nat.ModEq.sum_zero hall
    change (∑ q ∈ B, (f q).factorization z)%2=0 at hzero
    rw [←hs] at hzero
    have h1 := Nat.odd_iff.mp hoddR
    omega
  obtain ⟨q,hq,hodd⟩ := hex
  have hqpf := Finset.mem_of_mem_erase hq
  have hqz : q≠z := by
    intro hsame
    subst q
    have hd : z ∣ f z := by
      by_contra h
      have h0 := Nat.factorization_eq_zero_of_not_dvd h
      rw [h0] at hodd
      exact (by decide : ¬Odd (0 : ℕ)) hodd
    have hp := fact_pos hqpf
    have hpow : z ∣ z^n.factorization z := dvd_pow_self _ (by omega)
    have h1 : z ∣ 1 := (Nat.dvd_add_right hpow).mp (by simpa only [f,Nat.add_comm 1] using hd)
    exact hz.ne_one (Nat.dvd_one.mp h1)
  exact ⟨q,hqpf,Finset.ne_of_mem_erase hq,hqz,hodd⟩

/-- Necessary conditions on the repeated prime and its other odd-prime source. -/
theorem forced_odd_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (h8 : 8 ∣ padicValNat 2 n) :
    ∃ z : ℕ, z.Prime ∧ z^2 ∣ n ∧ z%96=65 ∧ 257≤z ∧
      Odd ((2^(padicValNat 2 n)+1).factorization z) ∧
      (∀ t : ℕ, 2≤t → 2^t ∣ padicValNat 2 n → 2^(t+2) ∣ z-1) ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠z ∧ Odd ((1+q^n.factorization q).factorization z) := by
  let a := padicValNat 2 n
  have hn0 : n≠0 := hn.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have ha0 : 1≤a := by simpa only [a,←fact2_eq] using (fact_pos h2pf)
  obtain ⟨b,hb⟩ := h8
  change a=8*b at hb
  have hme := pmod_two_even (q := 2) (e := a) (by decide) (by omega)
  obtain ⟨z,hz,hz3,ho⟩ := odd_factor_two_mod_three (M := 2^a+1) (by omega)
  have hzp := Nat.prime_of_mem_primeFactors hz
  have hdiv := Nat.dvd_of_mem_primeFactors hz
  have hz2 : z≠2 := by
    rintro rfl
    have hp : 2 ∣ (2:ℕ)^a := dvd_pow_self _ (by omega)
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right hp).mp hdiv)
  have hzn : z ∣ n := dvd_of_dvd_two_mul (cop2 hzp hz2) (dvd_two_mul_of_src hn h2pf
    (by rw [fact2_eq, Nat.add_comm]; exact hdiv))
  have hzpf := Nat.mem_primeFactors.mpr ⟨hzp,hzn,hn0⟩
  have heven : Even (n.factorization z) := by
    apply Nat.even_iff.mpr
    by_contra! he
    have hres := pmod_two_odd hz3 (show n.factorization z%2=1 by omega)
    have hd3 : 3 ∣ 1+z^n.factorization z := Nat.dvd_of_mod_eq_zero (by omega)
    exact h3 (dvd_of_dvd_two_mul (by norm_num) (dvd_two_mul_of_src hn hzpf hd3))
  have hpow : z^2 ∣ n := by
    have hpos := fact_pos hzpf
    have hev := Nat.even_iff.mp heven
    exact (hzp.pow_dvd_iff_le_factorization hn0).2 (by omega)
  have h32 := modulus_of_eight (a := a) ⟨b,hb⟩ hzp hz2 hdiv
  obtain ⟨v,hv⟩ := h32
  have hzge := hzp.two_le
  have hres : z%96=65 := by omega
  have hzlarge : 257≤z := by
    by_contra! hsmall
    have bad : z=65 ∨ z=161 := by omega
    rcases bad with rfl | rfl <;> norm_num at hzp
  exact ⟨z,hzp,hpow,hres,hzlarge,ho,fun t ht htdiv => modulus_of_dyadic ht htdiv hzp hz2 hdiv,
    second_source_of_odd hn rfl hzp hz2 heven ho⟩


/-- An odd prime source of this z has cofactor 4 modulo 6. For even exponent
    the cofactor is 10 modulo 24. -/
theorem source_cofactor {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hq : q ∈ n.primeFactors) (hq2 : q≠2) (hz : z%96=65)
    (hd : z ∣ 1+q^n.factorization q) :
    ∃ u : ℕ, 1+q^n.factorization q=z*u ∧ u%6=4 ∧ (Even (n.factorization q) → u%24=10) := by
  let e := n.factorization q
  have hp := Nat.prime_of_mem_primeFactors hq
  have hqo := hp.odd_of_ne_two hq2
  have h2 : q^e%2=1 := Nat.odd_iff.mp hqo.pow
  have hthree : ¬3 ∣ q^e := fun h => h3 ((Nat.prime_three.dvd_of_dvd_pow h).trans (Nat.dvd_of_mem_primeFactors hq))
  have hthree' : ¬3 ∣ 1+q^e := fun h => h3 (dvd_of_dvd_two_mul (by norm_num) (dvd_two_mul_of_src hn hq h))
  have hr : (1+q^e)%6=2 := by
    have h0 : q^e%3≠0 := fun h => hthree (Nat.dvd_of_mod_eq_zero h)
    have h1 : (1+q^e)%3≠0 := fun h => hthree' (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨u, hu⟩ := hd
  change 1+q^e=z*u at hu
  have hz6 : z%6=5 := by omega
  have h6 : u%6=4 := by
    rw [hu,Nat.mul_mod,hz6] at hr
    omega
  refine ⟨u,hu,h6,?_⟩
  rintro ⟨j,hj⟩
  change e=j+j at hj
  have hodd := Nat.odd_iff.mp hqo
  have hbase : q^2 ≡ 1 [MOD 8] := by
    change q^2%8=1
    rw [Nat.pow_mod]
    have cert : ∀ r : Fin 8, r.val%2=1 → r.val^2%8=1 := by decide
    exact cert ⟨q%8,Nat.mod_lt _ (by decide)⟩ (by dsimp only; omega)
  have h8 : q^e%8=1 := by
    rw [show e=2*j by omega,pow_mul]
    simpa [Nat.ModEq] using hbase.pow j
  have hsum : (1+q^e)%8=2 := by omega
  have hz8 : z%8=1 := by omega
  rw [hu,Nat.mul_mod,hz8,one_mul,Nat.mod_mod] at hsum
  omega

end Erdos1052.OddSources
