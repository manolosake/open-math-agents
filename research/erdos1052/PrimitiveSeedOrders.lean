import research.erdos1052.LargeIndexSeeds
import Mathlib.NumberTheory.Multiplicity

/-!
# Orders of support primes in the exponent seed

The seed is squarefree at a support prime. Lifting the exponent excludes
that prime from the exponent itself. Its cyclotomic index is therefore
its exact multiplicative order modulo the prime.
-/

namespace Erdos1052.ForcedCore

open Polynomial

theorem support_seed_not_dvd_exponent {a c q : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (mem : q ∈ S) (ho : q ≠ 2) (seed : q ∣ 2^a+1) : ¬ q ∣ a := by
  intro qa
  obtain ⟨b,eq⟩ := qa
  have hp := (H.primes q mem).1
  let : Fact q.Prime := ⟨hp⟩
  let x : ℕ := 2^b
  have expo : 2^a = x^q := by rw [eq,Nat.mul_comm q b,pow_mul]
  rw [expo] at seed
  have modz := (ZMod.natCast_eq_zero_iff (x^q+1) q).mpr seed
  push_cast at modz
  rw [ZMod.pow_card] at modz
  have base : q ∣ x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact modz)
  have clean : ¬q ∣ x := by
    intro div
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow div))
  have odd := hp.odd_of_ne_two ho
  have lte := padicValNat.pow_add_pow odd (x := x) (y := 1) base clean odd
  simp only [one_pow] at lte
  simp only [← Nat.factorization_def _ hp,hp.factorization_self] at lte
  have basePos := hp.factorization_pos_of_dvd (Nat.succ_ne_zero x) base
  change 0 < (x+1).factorization q at basePos
  have two : 2 ≤ (x^q+1).factorization q := by rw [lte]; omega
  apply support_seed_square_excluded H mem ho
  rw [expo,← pow_two]
  exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr two

private theorem cast_cyclotomic_two_zmod (q i : ℕ) :
    (cyclotomicAtTwo i : ZMod q) = (cyclotomic i (ZMod q)).eval 2 := by
  unfold cyclotomicAtTwo
  rw [Nat.cast_natAbs,abs_of_pos (cyclotomic_pos' i (by norm_num : (1:ℤ)<2))]
  simpa using (cyclotomic.eval_apply (2:ℤ) i (algebraMap ℤ (ZMod q))).symm

theorem order_of_support_cyclotomic_prime {a c q i : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (mem : q ∈ S) (ho : q ≠ 2) (idx : i ∈ (2*a).divisors \ a.divisors)
    (factor : q ∣ cyclotomicAtTwo i) : orderOf (2 : ZMod q) = i ∧ i ∣ q-1 := by
  have hp := (H.primes q mem).1
  let : Fact q.Prime := ⟨hp⟩
  have dv : cyclotomicAtTwo i ∣ 2^a+1 := by
    rw [← seed_cyclotomic_product ha]
    exact Finset.dvd_prod_of_mem _ idx
  have no := support_seed_not_dvd_exponent H mem ho (factor.trans dv)
  have q2 : ¬q ∣ 2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have qi : ¬q ∣ i := fun divides => (hp.dvd_mul.mp
    (divides.trans (Nat.mem_divisors.mp (Finset.mem_sdiff.mp idx).1).1)).elim q2 no
  let : NeZero (i : ZMod q) := ⟨fun z => qi ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  have val := (ZMod.natCast_eq_zero_iff _ _).mpr factor
  rw [cast_cyclotomic_two_zmod] at val
  have ord := (isRoot_cyclotomic_iff.mp (show (cyclotomic i (ZMod q)).IsRoot 2 from val)).eq_orderOf
  have nz : (2 : ZMod q) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff 2 q).mp q2)
  exact ⟨ord.symm,ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

theorem index_outside_core_has_primitive_support {a c i : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (ho : ∀ q ∈ S, q ≠ 2) (idx : i ∈ (2*a).divisors \ a.divisors)
    (outside : ¬ i ∣ (2*c).factorial) :
    ∃ q ∈ S, q ∣ cyclotomicAtTwo i ∧ orderOf (2 : ZMod q)=i ∧ i ∣ q-1 ∧ i<q := by
  have large : c < cyclotomicAtTwo i := by
    by_contra! small
    exact outside (index_dvd_factorial_of_cyclotomic_le
      (Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp idx).1) small)
  have dvd : cyclotomicAtTwo i ∣ 2^a+1 := by
    rw [← seed_cyclotomic_product ha]
    exact Finset.dvd_prod_of_mem _ idx
  obtain ⟨q,hq,_,hdiv⟩ := large_seed_divisor_has_large_prime H ha (B := 0) dvd
    (by simpa [smallSeedProduct,Nat.primesLE_zero,supportProd] using large)
  obtain ⟨ord,qd⟩ := order_of_support_cyclotomic_prime H ha hq (ho q hq) idx hdiv
  have pos := (H.primes q hq).1.one_lt
  have le := Nat.le_of_dvd (by omega : 0<q-1) qd
  exact ⟨q,hq,hdiv,ord,qd,by omega⟩

theorem shift_coprime_of_index_cover {c i q : ℕ} (hc : Odd c) (kp : 1<q) (div : i ∣ q-1)
    (core : ∀ p ∈ c.primeFactors, p ∣ i) : Nat.Coprime (1+q) c := by
  apply Nat.coprime_of_dvd
  intro p hp shift pc
  have pred : p ∣ q-1 := (core p (Nat.mem_primeFactors.mpr ⟨hp,pc,hc.pos.ne'⟩)).trans div
  have gap := Nat.dvd_sub shift pred
  have two : 1+q-(q-1) = 2 := by omega
  rw [two] at gap
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp gap
  exact hc.not_two_dvd_nat (eq ▸ pc)

theorem core_primes_in_index_give_pure_seed {a c i : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (hc : Odd c) (ho : ∀ q ∈ S, q ≠ 2) (idx : i ∈ (2*a).divisors \ a.divisors)
    (outside : ¬ i ∣ (2*c).factorial) (core : ∀ p ∈ c.primeFactors, p ∣ i) :
    ∃ q ∈ pureSeedSupport c a S, orderOf (2 : ZMod q)=i ∧ i<q := by
  obtain ⟨q,mem,factor,ord,div,large⟩ := index_outside_core_has_primitive_support H ha ho idx outside
  have kp := (H.primes q mem).1.one_lt
  have pure := shift_coprime_of_index_cover hc kp div core
  have seed : q ∣ 2^a+1 := by
    rw [← seed_cyclotomic_product ha]
    exact factor.trans (Finset.dvd_prod_of_mem _ idx)
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem,seed⟩,pure⟩,ord,large⟩

theorem two_core_multiple_indices_force_pure_pair {a c B i j : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B) (diff : i≠j)
    (first : i ∈ (2*a).divisors \ a.divisors) (second : j ∈ (2*a).divisors \ a.divisors)
    (outsideI : ¬ i ∣ (2*c).factorial) (outsideJ : ¬ j ∣ (2*c).factorial)
    (largeI : B ≤ i) (largeJ : B ≤ j) (core : ∀ p ∈ c.primeFactors, p ∣ i ∧ p ∣ j) :
    ∃ q r : ℕ, PureSeedExample c a S q r ∧ B < min q r := by
  have ha : 0<a := by have := D.exponent; omega
  obtain ⟨q,qU,qo,qi⟩ := core_primes_in_index_give_pure_seed (D.completion hc) ha hc D.not_two
    first outsideI (fun p hp => (core p hp).1)
  obtain ⟨r,rU,ro,rj⟩ := core_primes_in_index_give_pure_seed (D.completion hc) ha hc D.not_two
    second outsideJ (fun p hp => (core p hp).2)
  have ne : q≠r := by rintro rfl; exact diff (qo.symm.trans ro)
  exact ⟨q,r,pure_example_of_distinct_seeds D hc qU rU ne (by omega) (by omega),
    lt_min (largeI.trans_lt qi) (largeJ.trans_lt rj)⟩

end Erdos1052.ForcedCore
