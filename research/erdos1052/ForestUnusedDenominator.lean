import research.erdos1052.ForestResidualCompletion
import research.erdos1052.RecurrentShiftPrimes

/-!
# Which odd primes remain in a limiting forest denominator

Every shifted vertex beyond the first vertices has a single odd prime
factor, its preceding ray vertex. All unused support primes therefore
occur in the finite exceptional set. The primes outside the core that
divide the reduced denominator are exactly these unused primes.
The maximal valuation consumed from each core prime is attained on the
finite set of exceptional vertices and first ray vertices.
-/

namespace Erdos1052.ForcedCore

theorem BinaryRayCover.factor_outside_firstSet {c p q : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (H : LimitingSupport c L) (prime : p.Prime) (odd : p ≠ 2)
    (ql : q ∈ L) (outside : q ∉ R.firstSet) (div : p ∣ 1+q) :
    p ∈ chainFamily R.I R.Q := by
  classical
  rcases (Set.ext_iff.mp R.cover q).mp ql with exc | ⟨i,hi,n,rfl⟩
  · exact (outside (Finset.mem_union_left _ exc)).elim
  · cases n with
    | zero => exact (outside (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩))).elim
    | succ n =>
      have dp : p ∣ 2^(R.e i n)*R.Q i n := by
        simpa only [Nat.add_comm 1,(R.steps i hi n).2] using div
      have notTwo : ¬p ∣ 2^(R.e i n) := fun d => odd
        ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow d))
      have predecessor := (prime.dvd_mul.mp dp).resolve_left notTwo
      have eq := (Nat.prime_dvd_prime_iff_eq prime (H.primes _ (R.ray_mem hi n)).1).mp predecessor
      exact ⟨i,hi,n,eq.symm⟩

theorem BinaryRayCover.unused_iff_firstSet {c p : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (H : LimitingSupport c L) :
    p ∈ unusedShiftPrimes c L ↔ p ∈ R.D ∧ ¬p ∣ sigma c*shifts R.firstSet := by
  classical
  have noRay {p : ℕ} (pd : p ∈ R.D) : p ∉ chainFamily R.I R.Q := by
    rintro ⟨i,hi,n,eq⟩
    exact R.outside i hi n (eq ▸ pd)
  constructor
  · intro unused
    have pd : p ∈ R.D := by
      rcases (Set.ext_iff.mp R.cover p).mp unused.1 with exc | ⟨i,hi,n,rfl⟩
      · exact exc
      · apply False.elim
        apply unused.2.2 _ (R.ray_mem hi (n+1))
        rw [Nat.add_comm 1,(R.steps i hi n).2]
        exact dvd_mul_left _ _
    have pp := (H.primes p unused.1).1
    refine ⟨pd,?_⟩
    intro div
    rcases pp.dvd_mul.mp div with core | shifted
    · exact unused.2.1 core
    · obtain ⟨q,qf,dq⟩ := pp.prime.dvd_finsetProd_iff (fun q => 1+q) |>.mp shifted
      exact unused.2.2 q (R.firstSet_mem qf) dq
  · rintro ⟨pd,noU⟩
    have pl := R.exceptions_mem pd
    have pr := H.primes p pl
    refine ⟨pl,fun d => noU (dvd_mul_of_dvd_left d _),?_⟩
    intro q ql div
    by_cases first : q ∈ R.firstSet
    · exact noU (dvd_mul_of_dvd_right (div.trans (Finset.dvd_prod_of_mem (fun q => 1+q) first)) _)
    · exact noRay pd (R.factor_outside_firstSet H pr.1 pr.2.1 ql first div)

private theorem supportProd_valuation {c p : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (H : LimitingSupport c L) :
    (supportProd R.D).factorization p = if p ∈ R.D then 1 else 0 := by
  unfold supportProd
  rw [Nat.factorization_prod_apply (fun q hq => (H.primes q (R.exceptions_mem hq)).1.ne_zero)]
  calc
    ∑ q ∈ R.D, q.factorization p = ∑ q ∈ R.D, (if q = p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(H.primes q (R.exceptions_mem hq)).1.factorization,Finsupp.single_apply]
    _ = _ := by simp

theorem BinaryRayCover.denominator_noncore_iff_unused {c T p : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (H : LimitingSupport c L) (hc : Odd c) (tp : 0<T)
    (fac : c*supportProd R.D = ordCompl[2] (sigma c*shifts R.firstSet)*T)
    (prime : p.Prime) (core : ¬p ∣ c) :
    p ∣ T ↔ p ∈ unusedShiftPrimes c L := by
  classical
  rw [R.unused_iff_firstSet H]
  let U := sigma c*shifts R.firstSet
  have up : 0<U := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have kp : 0<ordCompl[2] U := Nat.ordCompl_pos 2 up.ne'
  have dp : 0<supportProd R.D := Finset.prod_pos fun q hq => (H.primes q (R.exceptions_mem hq)).1.pos
  by_cases odd : p=2
  · subst p
    have dodd : Odd (supportProd R.D) := by
      apply Finset.prod_induction (fun q : ℕ => q) Odd (fun _ _ => Odd.mul) odd_one
      intro q hq
      have pr := H.primes q (R.exceptions_mem hq)
      exact pr.1.odd_of_ne_two pr.2.1
    have td : T ∣ c*supportProd R.D := ⟨ordCompl[2] U,fac.trans (Nat.mul_comm _ _)⟩
    have todd := (hc.mul dodd).of_dvd_nat td
    have nt : ¬2 ∣ T := fun h => (Nat.not_even_iff_odd.mpr todd) (even_iff_two_dvd.mpr h)
    have nD : 2 ∉ R.D := fun h => (H.primes 2 (R.exceptions_mem h)).2.1 rfl
    simp [nt,nD]
  have vals := congrArg (fun n : ℕ => n.factorization p) fac
  change (c*supportProd R.D).factorization p = (ordCompl[2] U*T).factorization p at vals
  rw [Nat.factorization_mul hc.pos.ne' dp.ne',Nat.factorization_mul kp.ne' tp.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd core,
    Nat.zero_add,supportProd_valuation R H,Nat.factorization_ordCompl,Finsupp.erase_ne odd] at vals
  have posT : p ∣ T ↔ 0<T.factorization p := ⟨prime.factorization_pos_of_dvd tp.ne',fun h => Nat.dvd_of_factorization_pos h.ne'⟩
  have posU : p ∣ U ↔ 0<U.factorization p := ⟨prime.factorization_pos_of_dvd up.ne',fun h => Nat.dvd_of_factorization_pos h.ne'⟩
  change p ∣ T ↔ p ∈ R.D ∧ ¬p ∣ U
  rw [posT,posU]
  by_cases pd : p ∈ R.D
  · rw [if_pos pd] at vals
    simp only [pd,true_and]
    omega
  · rw [if_neg pd] at vals
    simp only [pd,false_and,iff_false]
    omega

theorem BinaryRayCover.core_valuation_maximized_at_firstSet {c t : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (H : LimitingSupport c L) (hc : Odd c)
    (ht : t ∈ c.primeFactors) (E : Finset ℕ) (sub : (E : Set ℕ) ⊆ L) :
    (sigma c*shifts E).factorization t ≤ (sigma c*shifts R.firstSet).factorization t := by
  classical
  have prime := Nat.prime_of_mem_primeFactors ht
  have core := Nat.dvd_of_mem_primeFactors ht
  have odd := hc.ne_two_of_dvd_nat core
  have noL : t ∉ L := fun tl => (H.primes t tl).2.2 core
  have zero (q : ℕ) (ql : q ∈ L) (outside : q ∉ R.firstSet) : (1+q).factorization t = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro div
    obtain ⟨i,hi,n,eq⟩ := R.factor_outside_firstSet H prime odd ql outside div
    exact noL (eq ▸ R.ray_mem hi n)
  have split : (∑ q ∈ E, (1+q).factorization t) =
      ∑ q ∈ E ∩ R.firstSet, (1+q).factorization t := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro q qe notInter
    exact zero q (sub qe) (fun qf => notInter (Finset.mem_inter.mpr ⟨qe,qf⟩))
  have bound : (∑ q ∈ E, (1+q).factorization t) ≤
      ∑ q ∈ R.firstSet, (1+q).factorization t := by
    rw [split]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; exact Nat.zero_le _)
  have snz : sigma c ≠ 0 := (Finset.prod_pos fun q _ => by omega).ne'
  have nz (F : Finset ℕ) : shifts F ≠ 0 := (Finset.prod_pos fun q _ => by omega).ne'
  rw [Nat.factorization_mul snz (nz E),Nat.factorization_mul snz (nz R.firstSet),
    Finsupp.add_apply,Finsupp.add_apply]
  unfold shifts
  rw [Nat.factorization_prod_apply (by intros; omega),Nat.factorization_prod_apply (by intros; omega)]
  omega

theorem BinaryRayCover.universal_core_deficit_iff_firstSet {c t : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (H : LimitingSupport c L) (hc : Odd c)
    (ht : t ∈ c.primeFactors) :
    (∀ E : Finset ℕ, (E : Set ℕ) ⊆ L →
      (sigma c*shifts E).factorization t < c.factorization t) ↔
      (sigma c*shifts R.firstSet).factorization t < c.factorization t := by
  constructor
  · intro deficit
    exact deficit R.firstSet R.firstSet_mem
  · intro deficit E sub
    exact (R.core_valuation_maximized_at_firstSet H hc ht E sub).trans_lt deficit

end Erdos1052.ForcedCore
