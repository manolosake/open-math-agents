import research.erdos1052.FiveOddFourMissing12703Certificate
import research.erdos1052.FiveOddFourMissing12799Certificate
import research.erdos1052.FiveOddFourMissing16381Certificate

/-! The additional required primes and occupied supplier slots after 19477 is forced. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_19477_required_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ,p+1=997*k ∧ k%6=2 ∧ 121633≤p) :
    ({12703,12799,16381}:Finset ℕ)⊆P ∧
    ∀ p∈P, (397∣p+1 → p=12703) ∧ (8191∣p+1 → p=16381) := by
  have p12703 := five_odd_four_997_forces_12703_after_19477 prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p5839 source127 source997
  have p12799 := five_odd_four_997_forces_12799_after_19477 prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p5839 source127 source997
  have p16381 := five_odd_four_997_forces_16381_after_19477 prime balance ares no2mod3 minimum emin
    four e3 core no313 p997 p5839 source127 source997
  have odd : Odd a := Nat.odd_iff.mpr (by omega)
  have required := five_odd_four_5839_required_primes prime balance odd no2mod3 minimum emin
    four core no313 p997 p5839 source127 source997
  have p8191 : 8191∈P := required (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨?_,?_⟩
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact p12703
    · exact p12799
    · exact p16381
  · intro p hp
    exact ⟨fun d => unique 397 (by norm_num) (by decide) (by decide) p hp 12703 p12703 d (by decide),
      fun d => unique 8191 (prime _ p8191).1 (by decide) (by decide) p hp 16381 p16381 d (by decide)⟩

end Erdos1052.ForcedCore
