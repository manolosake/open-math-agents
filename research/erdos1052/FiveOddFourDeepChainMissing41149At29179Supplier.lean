import research.erdos1052.FiveOddFourDeepChainMissing41149At29179Certificate

/-! Uniqueness of 41149 as the supplier of 823 in the large-19477 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_823_supplied_by_41149_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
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
    41149∈P ∧ ∀ r∈P, 823∣r+1 → r=41149 := by
  have present : 41149∈P := by
    by_contra absent
    exact five_odd_four_deep_chain_excludes_absence_of_41149_at_29179
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have p823 := (five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four core no313
    p997 source997' 823 (by decide)).1
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨present,?_⟩
  intro r hr div
  exact unique 823 (prime _ p823).1 (by decide) (by decide) r hr 41149 present div (by decide)

end Erdos1052.ForcedCore
