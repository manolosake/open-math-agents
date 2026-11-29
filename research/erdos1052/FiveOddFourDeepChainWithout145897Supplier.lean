import research.erdos1052.FiveOddFourDeepChainWithout145897Certificate

/-! The simple supplier of 72949 in the branch where it supplies 1459. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_72949_supplied_by_145897_at_72949 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (p72949 : 72949∈P)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p) :
    145897∈P ∧ ∀ r∈P, 72949∣r+1 → r=145897 := by
  have p145897 : 145897∈P := by
    by_contra no145897
    exact five_odd_four_deep_chain_excludes_absence_of_145897_at_72949
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      p72949 source2557 source2539 source8191 source19477 no145897
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨p145897,?_⟩
  intro t ht dt
  exact unique 72949 (prime _ p72949).1 (by decide) (by decide) t ht 145897 p145897 dt (by decide)

end Erdos1052.ForcedCore
