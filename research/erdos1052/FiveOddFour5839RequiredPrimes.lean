import research.erdos1052.FiveOddFour5839Support1999
import research.erdos1052.FiveOddFour5839Support2539
import research.erdos1052.FiveOddFour5839Support2557
import research.erdos1052.FiveOddFour5839Support4999
import research.erdos1052.FiveOddFour5839Support5077
import research.erdos1052.FiveOddFour5839Support5113
import research.erdos1052.FiveOddFour5839Support5119
import research.erdos1052.FiveOddFour5839Support8191

/-! Compulsory small primes and occupied shifts in the 5839 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_required_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P, 127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) :
    ({1999,2539,2557,4999,5077,5113,5119,8191}:Finset ℕ)⊆P := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact five_odd_four_997_forces_1999_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_2539_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_2557_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_4999_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_5077_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_5113_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_5119_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997
  · exact five_odd_four_997_forces_8191_after_5839 prime balance odd no2mod3
      minimum emin four core no313 p997 p5839 source127 source997

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_occupied_shifts {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P, 127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P, ∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) :
    ∀ p∈P, (127∣p+1 → p=2539) ∧ (1279∣p+1 → p=2557) ∧
      (2539∣p+1 → p=5077) ∧ (2557∣p+1 → p=5113) := by
  have support := five_odd_four_5839_required_primes prime balance odd no2mod3
    minimum emin four core no313 p997 p5839 source127 source997
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  intro p hp
  exact ⟨fun d => unique 127 (by decide) (by decide) (by decide) p hp 2539 (support (by decide)) d (by decide),
    fun d => unique 1279 (by decide) (by decide) (by decide) p hp 2557 (support (by decide)) d (by decide),
    fun d => unique 2539 (by norm_num) (by decide) (by decide) p hp 5077 (support (by decide)) d (by decide),
    fun d => unique 2557 (by norm_num) (by decide) (by decide) p hp 5113 (support (by decide)) d (by decide)⟩

end Erdos1052.ForcedCore
