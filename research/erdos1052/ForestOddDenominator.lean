import research.erdos1052.ForestNormalizedProduct

/-!
# The odd denominator of the normalized forest product

Every prime on a ray already divides its successor's shift. The unit
of valuation spent on that successor leaves no capacity in the shifts
of the exceptional vertices and the first vertices. This observation
also appears in @sitrucp's desk note 245858. We use it to cancel every
odd numerator factor of the normalized product. A deficient core prime
survives in the reduced denominator.
-/

namespace Erdos1052.ForcedCore

private theorem ray_successor_not_first {c : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (H : LimitingSupport c L) {i : ℕ} (hi : i ∈ R.I) (n : ℕ) :
    R.Q i (n+1) ∉ R.firstSet := by
  intro mem
  rcases Finset.mem_union.mp mem with exc | head
  · exact R.outside i hi _ exc
  · obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp head
    by_cases same : i=j
    · subst j
      have inc := chain_strictMono (fun m => (H.primes _ (R.ray_mem hi m)).1)
        (fun m => (R.steps i hi m).1) (fun m => (R.steps i hi m).2)
      exact (inc (Nat.zero_lt_succ n)).ne eq
    · exact Set.disjoint_left.mp (R.apart i hi j hj same) ⟨n+1,rfl⟩ ⟨0,eq⟩

theorem BinaryRayCover.ray_valuation_zero {c : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (H : LimitingSupport c L) {i : ℕ} (hi : i ∈ R.I) (n : ℕ) :
    (sigma c*shifts R.firstSet).factorization (R.Q i n) = 0 := by
  classical
  let p := R.Q i n
  let z := R.Q i (n+1)
  have pl : p ∈ L := R.ray_mem hi n
  obtain ⟨prime,odd,core⟩ := H.primes p pl
  have sub : ((insert z R.firstSet : Finset ℕ) : Set ℕ) ⊆ L := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hf
    · exact R.ray_mem hi (n+1)
    · exact R.firstSet_mem hf
  have cap := H.capacity _ sub p odd
  have notFirst : z ∉ R.firstSet := ray_successor_not_first R H hi n
  have split : sigma c*shifts (insert z R.firstSet) = (sigma c*shifts R.firstSet)*(1+z) := by
    simp only [shifts,Finset.prod_insert notFirst]
    ring
  have nz : sigma c*shifts R.firstSet ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have parent : p ∣ 1+z := by
    rw [Nat.add_comm 1 z,(R.steps i hi n).2]
    exact dvd_mul_left _ _
  have used := prime.factorization_pos_of_dvd (by omega : 1+z ≠ 0) parent
  rw [split,Nat.factorization_mul nz (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd core,if_pos pl] at cap
  change (sigma c*shifts R.firstSet).factorization p = 0
  omega

theorem BinaryRayCover.odd_numerator_dvd {c : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (hc : 0<c) (H : LimitingSupport c L) :
    ordCompl[2] (sigma c*shifts R.firstSet) ∣ c*supportProd R.D := by
  classical
  let U := sigma c*shifts R.firstSet
  have unz : U ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have dnz : supportProd R.D ≠ 0 := (Finset.prod_pos (fun p hp => (H.primes p (R.exceptions_mem hp)).1.pos)).ne'
  apply (Nat.factorization_le_iff_dvd (Nat.ordCompl_pos 2 unz).ne' (mul_ne_zero hc.ne' dnz)).mp
  intro p
  rw [Nat.factorization_ordCompl,Nat.factorization_mul hc.ne' dnz,Finsupp.add_apply]
  by_cases two : p=2
  · subst p
    simp
  rw [Finsupp.erase_ne two]
  dsimp only [U]
  have up := H.capacity R.firstSet R.firstSet_mem p two
  by_cases pd : p ∈ R.D
  · have pl := R.exceptions_mem pd
    have pos := (H.primes p pl).1.factorization_pos_of_dvd dnz (Finset.dvd_prod_of_mem (fun q => q) pd)
    rw [if_pos pl] at up
    omega
  by_cases pl : p ∈ L
  · rcases (Set.ext_iff.mp R.cover p).mp pl with exc | ⟨i,hi,n,eq⟩
    · exact (pd exc).elim
    · subst p
      rw [R.ray_valuation_zero H hi n]
      exact Nat.zero_le _
  · rw [if_neg pl] at up
    omega

/-- In lowest terms the numerator is a power of two, and the positive odd
denominator records the exact unused valuation of each core prime after
accounting for the exceptional vertices and all first vertices. -/
theorem BinaryRayCover.normalized_product_odd_denominator {c : ℕ} {L : Set ℕ}
    (R : BinaryRayCover L) (hc : Odd c) (H : LimitingSupport c L) :
    ∃ b T : ℕ, 0<T ∧ Odd T ∧ T ∣ c*supportProd R.D ∧ Nat.Coprime (2^b) T ∧
      c*supportProd R.D = ordCompl[2] (sigma c*shifts R.firstSet)*T ∧
      (sigma c*shifts R.firstSet).factorization 2 = b+1 ∧
      (∀ t ∈ c.primeFactors, T.factorization t =
        c.factorization t-(sigma c*shifts R.firstSet).factorization t) ∧
      (∏ i ∈ R.I, normalizedChainLimit (R.Q i) (R.e i)) = (2:ℝ)^b/T := by
  classical
  let U := sigma c*shifts R.firstSet
  let K := ordCompl[2] U
  have Upos : 0<U := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  have Kpos : 0<K := Nat.ordCompl_pos 2 Upos.ne'
  have Dpos : 0<supportProd R.D := Finset.prod_pos fun p hp => (H.primes p (R.exceptions_mem hp)).1.pos
  obtain ⟨T,fac⟩ := R.odd_numerator_dvd hc.pos H
  change c*supportProd R.D = K*T at fac
  have Tpos : 0<T := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := Nat.mul_pos hc.pos Dpos
    rw [fac,Nat.mul_zero] at this
    omega
  have Td : T ∣ c*supportProd R.D := ⟨K,fac.trans (Nat.mul_comm _ _)⟩
  have Dodd : Odd (supportProd R.D) := by
    apply Finset.prod_induction (fun p : ℕ => p) Odd (fun _ _ => Odd.mul) odd_one
    intro p hp
    have pr := H.primes p (R.exceptions_mem hp)
    exact pr.1.odd_of_ne_two pr.2.1
  have Todd := (hc.mul Dodd).of_dvd_nat Td
  obtain ⟨i,hi⟩ := R.nonempty
  have qi := H.primes _ (R.ray_mem hi 0)
  obtain ⟨j,hj⟩ := qi.1.odd_of_ne_two qi.2.1
  have evenQ : 2 ∣ 1+R.Q i 0 := ⟨j+1,by omega⟩
  have evenU : 2 ∣ U := dvd_mul_of_dvd_right (evenQ.trans
    (Finset.dvd_prod_of_mem (fun q => 1+q) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i,hi,rfl⟩) : R.Q i 0 ∈ R.firstSet))) _
  have vp := Nat.prime_two.factorization_pos_of_dvd Upos.ne' evenU
  let b := U.factorization 2 - 1
  have exp : U.factorization 2 = b+1 := by dsimp [b]; omega
  have uf := Nat.ordProj_mul_ordCompl_eq_self U 2
  change 2^(U.factorization 2)*K = U at uf
  rw [exp,pow_succ] at uf
  refine ⟨b,T,Tpos,Todd,Td,(Nat.coprime_two_left.mpr Todd).pow_left b,fac,exp,?_,?_⟩
  · intro t ht
    have pt := Nat.prime_of_mem_primeFactors ht
    have nt := hc.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors ht)
    have val := congrArg (fun x : ℕ => x.factorization t) fac
    simp only [Nat.factorization_mul hc.pos.ne' Dpos.ne',Nat.factorization_mul Kpos.ne' Tpos.ne',
      Finsupp.add_apply] at val
    have Kval : K.factorization t = U.factorization t := by
      simp only [K,Nat.factorization_ordCompl,Finsupp.erase_ne nt]
    have outside : ¬t ∣ supportProd R.D := by
      apply pt.coprime_iff_not_dvd.mp
      apply Nat.coprime_prod_right_iff.mpr
      intro z zd
      have zprime := H.primes z (R.exceptions_mem zd)
      apply pt.coprime_iff_not_dvd.mpr
      intro tz
      have eq := (Nat.prime_dvd_prime_iff_eq pt zprime.1).mp tz
      exact zprime.2.2 (eq ▸ Nat.dvd_of_mem_primeFactors ht)
    rw [Kval,Nat.factorization_eq_zero_of_not_dvd outside,Nat.add_zero] at val
    change T.factorization t = c.factorization t-U.factorization t
    omega
  · rw [R.normalized_product hc.pos H]
    change (U:ℝ)/((2*c*supportProd R.D:ℕ):ℝ) = (2:ℝ)^b/T
    apply (div_eq_div_iff (by exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hc.pos) Dpos).ne')
      (by exact_mod_cast Tpos.ne')).mpr
    have id : U*T = 2^b*(2*c*supportProd R.D) := by
      calc
        U*T = (2^b*2*K)*T := by rw [uf]
        _ = 2^b*(2*(K*T)) := by ring
        _ = _ := by rw [← fac]; ring
    exact_mod_cast id

end Erdos1052.ForcedCore
