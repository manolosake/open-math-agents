import research.erdos1052.FiveOddFourDeepChainSmall9739Missing12799
import research.erdos1052.FiveOddFourDeepChainSmall9739Missing12703

/-! The required primes and binary exponent with 19477 as the supplier of 9739. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_small9739_after_large_8191_required_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p) :
    ({12799,12703}:Finset ℕ)⊆P ∧ ∀ r∈P, 397∣r+1 → r=12703 := by
  have p12799 := five_odd_four_997_forces_12799_with_19477_after_large_8191 prime balance odd a3 no2mod3
    minimum emin four e3 core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have p12703 := five_odd_four_997_forces_12703_with_19477_after_large_8191 prime balance odd a3 no2mod3
    minimum emin four e3 core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨?_,?_⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact p12799
    · exact p12703
  · intro r hr div
    exact unique 397 (by norm_num) (by decide) (by decide) r hr 12703 p12703 div (by decide)

def oddFourSmall9739AfterLarge8191Support : Finset ℕ := oddFourHigh2539SmallSupport ∪
  {9739,19477,12799,12703}

set_option maxRecDepth 16000 in
theorem five_odd_four_small9739_after_large_8191_support_subset {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p) : oddFourSmall9739AfterLarge8191Support⊆P := by
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have a3 : ¬3∣a := by omega
  have previous := five_odd_four_high2539_small_support_subset prime balance ares no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  have p9739 := five_odd_four_997_forces_9739_with_large_8191_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have p19477 := (five_odd_four_9739_supplied_by_19477_after_large_8191 prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191).1
  have more := (five_odd_four_small9739_after_large_8191_required_primes prime balance odd a3 no2mod3
    minimum emin four e3 core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191).1
  show oddFourSmall9739AfterLarge8191Support⊆P
  intro p hp
  rcases Finset.mem_union.mp hp with old|additional
  · exact previous old
  · simp only [Finset.mem_insert,Finset.mem_singleton] at additional
    rcases additional with rfl|rfl|rfl|rfl
    · exact p9739
    · exact p19477
    · exact more (by decide)
    · exact more (by decide)

set_option maxRecDepth 16000 in
theorem five_odd_four_small9739_after_large_8191_binary_exponent_at_least_109 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p) : 109≤a := by
  have subset := five_odd_four_small9739_after_large_8191_support_subset prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have lower : (∑ p∈oddFourSmall9739AfterLarge8191Support, (p+1).factorization 2) ≤
      ∑ p∈P, (p+1).factorization 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _)
  have count : (∑ p∈oddFourSmall9739AfterLarge8191Support, (p+1).factorization 2)=106 := by decide +kernel
  have full := five_binary_exponent_sum (by omega : 0<a) prime balance
  rw [count,full] at lower
  omega

end Erdos1052.ForcedCore
