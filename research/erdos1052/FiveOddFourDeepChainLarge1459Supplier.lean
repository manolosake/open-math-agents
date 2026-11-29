import research.erdos1052.FiveOddFourDeepChainLarge1459Certificate

/-! The three possible simple suppliers of 1459 in the large-19477 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_1459_supplier_options_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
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
    ∀ r∈P, 1459∣r+1 → r=29179 ∨ r=46687 ∨ r=72949 := by
  intro r hr dr
  obtain ⟨s,hs,ds,ls⟩ := source1459
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have lower : 29179≤r := by
    rwa [unique 1459 (prime _ p1459).1 (by decide) (by decide) r hr s hs dr ds]
  rcases five_odd_four_1459_large_supplier_cases prime balance no2mod3 core hr dr lower with first|large
  · exact Or.inl first
  rcases five_odd_four_1459_refined_high_supplier_cases prime balance no2mod3 core hr dr large with second|higher
  · exact Or.inr (Or.inl second)
  rcases five_odd_four_1459_further_supplier_cases prime balance no2mod3 core hr dr higher with third|upper
  · exact Or.inr (Or.inr third)
  · exact (five_odd_four_deep_chain_excludes_supplier_of_1459_at_least_116719
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      ⟨r,hr,dr,upper⟩ source2557 source2539 source8191 source19477).elim

end Erdos1052.ForcedCore
