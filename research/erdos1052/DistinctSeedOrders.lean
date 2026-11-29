import research.erdos1052.PrimitiveOrderIndices

/-!
# Distinct seed primes and the odd divisors of the exponent

For a positive exponent a, each divisor of its odd part supplies a distinct
prime in 2^a+1, with one possible exception when a is an odd multiple of
three. This follows by matching different orders to different primes using
the project's base-two Bang theorem. In a balanced completion, a repeated
prime in the part of the seed coming from the core uses the core budget,
while contributing just once to the set of possible primitive primes.
-/

namespace Erdos1052.ForcedCore

theorem six_is_new_index {a : ℕ} (ha : 0<a) :
    6 ∈ (2*a).divisors \ a.divisors ↔ Odd a ∧ 3 ∣ a := by
  simp only [Finset.mem_sdiff,Nat.mem_divisors,Nat.odd_iff]
  omega

theorem distinct_seed_primes_bound_new_indices {a : ℕ} (ha : 0<a) :
    ((2*a).divisors \ a.divisors).card ≤ (2^a+1).primeFactors.card + if Odd a ∧ 3∣a then 1 else 0 := by
  classical
  let I := (2*a).divisors \ a.divisors
  let P := (2^a+1).primeFactors
  have incl : I.erase 6 ⊆ P.image (fun q => orderOf (2:ZMod q)) := by
    intro i hi
    obtain ⟨six,idx⟩ := Finset.mem_erase.mp hi
    obtain ⟨q,prime,div,ord⟩ := new_index_has_prime_of_exact_order ha idx six
    exact Finset.mem_image.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨prime,div,by positivity⟩,ord⟩
  have count : (I.erase 6).card ≤ P.card := (Finset.card_le_card incl).trans Finset.card_image_le
  change I.card ≤ P.card + _
  by_cases six : 6 ∈ I
  · rw [if_pos ((six_is_new_index ha).mp six)]
    have := Finset.card_erase_add_one six
    omega
  · rw [if_neg (fun h => six ((six_is_new_index ha).mpr h)),Nat.add_zero]
    simpa only [Finset.erase_eq_of_notMem six] using count

theorem oddpart_divisors_le_distinct_seed_primes {a : ℕ} (ha : 0<a) :
    (ordCompl[2] a).divisors.card ≤ (2^a+1).primeFactors.card + if Odd a ∧ 3∣a then 1 else 0 := by
  have odd : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp h)
  have count := oddpart_divisor_card_le_new (s := a.factorization 2) odd
  rw [Nat.ordProj_mul_ordCompl_eq_self] at count
  exact count.trans (distinct_seed_primes_bound_new_indices ha)

/-- For exponent 3 the seed is 9. It has one prime factor, while the odd
part of 3 has two divisors, so the exceptional unit in the bound is necessary. -/
theorem exceptional_unit_is_needed :
    (ordCompl[2] 3).divisors.card=2 ∧ (2^3+1 : ℕ).primeFactors.card=1 := by
  decide +kernel

theorem noncore_index_count_le_large_seeds {a c B : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) :
    (((2*a).divisors \ a.divisors).filter (fun i => i≠6 ∧ i ∉ coreOrders c ∧ B ≤ i)).card ≤
      ((seedSupport a S).filter (fun q => B < q)).card := by
  classical
  let I := ((2*a).divisors \ a.divisors).filter (fun i => i≠6 ∧ i ∉ coreOrders c ∧ B ≤ i)
  let P := (seedSupport a S).filter (fun q => B < q)
  have incl : I ⊆ P.image (fun q => orderOf (2:ZMod q)) := by
    intro i hi
    obtain ⟨idx,six,noncore,large⟩ := Finset.mem_filter.mp hi
    obtain ⟨q,mem,ord,_,big⟩ := index_beyond_core_orders_has_support H ha idx six noncore
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨mem,large.trans_lt big⟩,ord⟩
  exact (Finset.card_le_card incl).trans Finset.card_image_le

theorem seed_distinct_factor_count {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (ha : 0<a) :
    (2^a+1).primeFactors.card = (Nat.gcd c (2^a+1)).primeFactors.card+(seedSupport a S).card := by
  classical
  let T := seedSupport a S
  have sub : T ⊆ S := Finset.filter_subset _ _
  have pr (q : ℕ) (hq : q ∈ T) := (H.primes q (sub hq)).1
  have pos : 0 < supportProd T := Finset.prod_pos fun q hq => (pr q hq).pos
  have primeSet : (supportProd T).primeFactors=T := Nat.primeFactors_prod pr
  have disj : Disjoint (Nat.gcd c (2^a+1)).primeFactors T := by
    apply Finset.disjoint_left.mpr
    intro q hm ht
    exact (H.primes q (sub ht)).2 ((Nat.mem_primeFactors.mp hm).2.1.trans (Nat.gcd_dvd_left ..))
  have eq := congrArg (fun n : ℕ => n.primeFactors.card) (seed_core_factorization H ha)
  change _ = (Nat.gcd c (2^a+1)*supportProd T).primeFactors.card at eq
  rw [Nat.primeFactors_mul (Nat.gcd_pos_of_pos_left _ H.core_pos).ne' pos.ne',primeSet,
    Finset.card_union_of_disjoint disj] at eq
  exact eq

theorem oddpart_divisors_and_repeated_core_cost {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (hc : Odd c) :
    (ordCompl[2] a).divisors.card + oddFactorCount (Nat.gcd c (2^a+1)) +
      oddFactorCount (Nat.gcd c (sigma c)) ≤ (pureSeedSupport c a S).card + oddFactorCount c +
      (Nat.gcd c (2^a+1)).primeFactors.card + if Odd a ∧ 3∣a then 1 else 0 := by
  classical
  let T := seedSupport a S
  have split : (pureSeedSupport c a S).card + (T.filter (fun q => ¬ Nat.Coprime (1+q) c)).card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun q => Nat.Coprime (1+q) c)
  have core := core_hit_count_budget H hc (T := T) (Finset.filter_subset _ _)
  have seed := seed_distinct_factor_count H ha
  have count := oddpart_divisors_le_distinct_seed_primes ha
  change _= _+T.card at seed
  omega

end Erdos1052.ForcedCore
