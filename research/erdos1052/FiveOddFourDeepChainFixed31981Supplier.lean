import research.erdos1052.FiveOddFourDeepChainFixed31981Certificate

/-! The simple supplier of 31249 in the large-19477 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_31249_supplied_by_62497_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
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
    62497∈P ∧ (∀ r∈P, 31249∣r+1 → r=62497) ∧ ¬217∣e := by
  have p62497 : 62497∈P := by
    by_contra no62497
    exact five_odd_four_deep_chain_excludes_absence_of_62497_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 no62497
  have prime31249 : Nat.Prime 31249 := by norm_num
  obtain ⟨_,_,unique,_,_,_,_,blocked⟩ := facts prime (hK5 e) balance
  refine ⟨p62497, ?_, ?_⟩
  · intro r hr div
    exact unique 31249 prime31249 (by decide) (by decide) r hr 62497 p62497 div (by decide)
  · intro divides
    have fourDvd : 4∣e := ⟨e/4,by omega⟩
    obtain ⟨k,hk⟩ : 868∣e := (show Nat.Coprime 4 217 by decide).mul_dvd_of_dvd_of_dvd fourDvd divides
    have oddK : Odd k := Nat.odd_iff.mpr (by omega)
    have modular : (5:ZMod 31249)^868 = -1 := by decide +kernel
    have seed : 31249∣1+5^e := by
      apply (ZMod.natCast_eq_zero_iff (1+5^e) 31249).mp
      push_cast
      rw [hk,pow_mul,modular,oddK.neg_one_pow]
      norm_num
    exact blocked 31249 prime31249 (by decide) (by decide) seed 62497 p62497 (by decide)

end Erdos1052.ForcedCore
