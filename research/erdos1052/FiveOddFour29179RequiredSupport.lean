import research.erdos1052.FiveOddFourDeepChainMissing12703At29179Certificate
import research.erdos1052.FiveOddFourDeepChainMandatoryRootsAt29179Proof
import research.erdos1052.FiveOddFourDeepChainMissing102397At29179Supplier
import research.erdos1052.FiveOddFourDeepChainMissing41149At29179Supplier
import research.erdos1052.FiveOddFourDeepChainHigh19477Missing20479
import research.erdos1052.FiveOddFourHigh2539RequiredPrimes

/-! The known mandatory support consumes the budget for any additional small prime. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFour29179RequiredSupport : Finset ℕ := oddFourHigh2539SmallSupport ∪
  {9739,19477,29179,24979,49957,15991,31981,31249,62497,41149,51199,102397,
   49999,79999,81919,12703,12799,20479}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_29179_required_support {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    oddFour29179RequiredSupport⊆P := by
  intro p hp
  rcases Finset.mem_union.mp hp with old|new
  · exact five_odd_four_high2539_small_support_subset_of_odd prime balance odd no2mod3
      minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 old
  · have p9739 := (five_odd_four_9739_support_with_large_8191_supplier
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191).1
    obtain ⟨close,_,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have p19477 : 19477∈P := by
      obtain ⟨r,hr,div,_⟩ := source19477
      exact close 19477 (by norm_num) (by decide) (by decide) r hr div
    have p29179 := (five_odd_four_1459_supplied_by_29179_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p24979 := (five_odd_four_1249_supplied_by_24979_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p49957 := (five_odd_four_24979_supplied_by_49957_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p15991 := (five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p31981 := (five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p62497 := (five_odd_four_31249_supplied_by_62497_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have p31249 := close 31249 (by norm_num) (by decide) (by decide) 62497 p62497 (by decide)
    have p41149 := (five_odd_four_823_supplied_by_41149_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477).1
    have members51199 := five_odd_four_51199_supplied_by_102397_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477
    have roots := five_odd_four_29179_has_three_more_roots prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    have p12703 : 12703∈P := by
      by_contra absent
      exact five_odd_four_deep_chain_excludes_absence_of_12703_at_29179
        prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
        source1459 source2557 source2539 source8191 source19477 absent
    have p12799 := five_odd_four_29179_has_root_12799 prime balance odd a3 no2mod3 minimum emin
      four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    have p20479 := five_odd_four_997_forces_20479_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477
    simp only [Finset.mem_insert,Finset.mem_singleton] at new
    rcases new with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact p9739
    · exact p19477
    · exact p29179
    · exact p24979
    · exact p49957
    · exact p15991
    · exact p31981
    · exact p31249
    · exact p62497
    · exact p41149
    · exact members51199.1
    · exact members51199.2.1
    · exact roots (by decide)
    · exact roots (by decide)
    · exact roots (by decide)
    · exact p12703
    · exact p12799
    · exact p20479

private theorem balance_abundance_lt_two {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p)) :
    (∏ p ∈ P, abundance p) < 2 := by
  have hp : 0 < ∏ p ∈ P, (p:ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (prime p hp).1.pos)
  have hs : 0 < ∏ p ∈ P, ((p:ℚ)+1) := Finset.prod_pos (fun _ _ => by positivity)
  have castBalance := congrArg (Nat.cast : ℕ → ℚ) balance
  push_cast at castBalance
  change (∏ p ∈ P, ((p:ℚ)+1)/(p:ℚ)) < 2
  rw [Finset.prod_div_distrib]
  apply (div_lt_iff₀ hp).2
  have smaller : (2:ℚ)^a * 5^e < (2^a+1)*(1+5^e) := by
    have h2 : 0 < (2:ℚ)^a := by positivity
    have h5 : 0 < (5:ℚ)^e := by positivity
    nlinarith
  have strict := mul_lt_mul_of_pos_right smaller hs
  rw [castBalance, pow_succ] at strict
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(2:ℚ)^a*5^e)
  calc
    _ < (2:ℚ)^a*2*5^e*(∏ p∈P,(p:ℚ)) := strict
    _ = _ := by ring

private theorem abundance_le_of_le {p q : ℕ} (positive : 0<p) (order : p≤q) :
    abundance q ≤ abundance p := by
  have hp : (0:ℚ)<p := by exact_mod_cast positive
  have hq : (0:ℚ)<q := by exact_mod_cast positive.trans_le order
  have ord : (p:ℚ)≤q := by exact_mod_cast order
  unfold abundance
  exact (div_le_div_iff₀ hq hp).mpr (by nlinarith)

private theorem support_product_mono {P T U : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2) (upper : T⊆P) (sub : U⊆T) :
    (∏ q∈U, abundance q) ≤ ∏ q∈T, abundance q := by
  have one (q : ℕ) (hq : q∈T) : 1≤abundance q := by
    have hpos : (0:ℚ)<q := by exact_mod_cast (prime q (upper hq)).1.pos
    exact (one_le_div hpos).mpr (le_add_of_nonneg_right zero_le_one)
  exact Finset.prod_le_prod_of_subset_of_one_le sub
    (fun q hq => zero_le_one.trans (one q (sub hq))) (fun q hq _ => one q hq)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_small_prime_is_required {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (required : oddFour29179RequiredSupport⊆P) (mem : p∈P) (small : p≤15492) :
    p∈oddFour29179RequiredSupport := by
  by_contra absent
  have sub : insert p oddFour29179RequiredSupport ⊆ P := Finset.insert_subset mem required
  have bound := support_product_mono prime (by rfl) sub
  rw [Finset.prod_insert absent] at bound
  have lower := abundance_le_of_le (prime p mem).1.pos small
  have factor : 0 ≤ ∏ q∈oddFour29179RequiredSupport, abundance q := by decide +kernel
  have gap : 2 ≤ abundance 15492 * (∏ q∈oddFour29179RequiredSupport, abundance q) := by decide +kernel
  exact (not_lt_of_ge (gap.trans ((mul_le_mul_of_nonneg_right lower factor).trans bound)))
    (balance_abundance_lt_two prime balance)

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_remaining_abundance_lt {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (required : oddFour29179RequiredSupport⊆P) :
    (∏ q∈P \ oddFour29179RequiredSupport, abundance q) < (100006455/100000000:ℚ) := by
  have factor : 0 ≤ ∏ q∈oddFour29179RequiredSupport, abundance q := by decide +kernel
  have gap : 2 ≤ (100006455/100000000:ℚ) * (∏ q∈oddFour29179RequiredSupport, abundance q) := by
    decide +kernel
  apply lt_of_mul_lt_mul_right _ factor
  rw [Finset.prod_sdiff required]
  exact (balance_abundance_lt_two prime balance).trans_le gap

theorem five_odd_four_29179_no_two_new_small_primes {a e p q : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (required : oddFour29179RequiredSupport⊆P)
    (pm : p∈P \ oddFour29179RequiredSupport) (qm : q∈P \ oddFour29179RequiredSupport)
    (psmall : p≤30984) (qsmall : q≤30984) : p=q := by
  by_contra distinct
  have sub : ({p,q}:Finset ℕ)⊆P \ oddFour29179RequiredSupport :=
    Finset.insert_subset pm (Finset.singleton_subset_iff.mpr qm)
  have pairBound := support_product_mono prime Finset.sdiff_subset sub
  rw [Finset.prod_pair distinct] at pairBound
  have ppos := (prime p (Finset.mem_sdiff.mp pm).1).1.pos
  have qpos := (prime q (Finset.mem_sdiff.mp qm).1).1.pos
  have pLower := abundance_le_of_le ppos psmall
  have qLower := abundance_le_of_le qpos qsmall
  have two : abundance 30984 * abundance 30984 ≤ abundance p * abundance q :=
    mul_le_mul pLower qLower (by norm_num [abundance]) (by unfold abundance; positivity)
  have gap : (100006455/100000000:ℚ) ≤ abundance 30984 * abundance 30984 := by
    norm_num [abundance]
  exact (not_lt_of_ge (gap.trans (two.trans pairBound)))
    (five_odd_four_29179_remaining_abundance_lt prime balance required)

end Erdos1052.ForcedCore
