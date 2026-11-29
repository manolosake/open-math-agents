import research.erdos1052.FiveOddFourDeepChainHigh1999Certificate
import research.erdos1052.FiveOddFourHigh1459Next

/-! The simple supplier of 1999 when the supplier of 19477 is large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477 {a e : ℕ} {P : Finset ℕ}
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
    15991∈P ∧ ∀ r∈P, 1999∣r+1 → r=15991 := by
  have p1999 := five_odd_four_997_forces_1999_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  obtain ⟨r,hr,dr,options⟩ := five_odd_four_1999_supplier_cases_with_large_1459_supplier
    prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
  have eq : r=15991 := by
    rcases options with small|second|large
    · exact small
    · exact (five_odd_four_deep_chain_excludes_large_suppliers_of_1999_and_19477
        prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
        source1459 source2557 source2539 source8191 source19477 ⟨r,hr,dr,second.ge⟩).elim
    · exact (five_odd_four_deep_chain_excludes_large_suppliers_of_1999_and_19477
        prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
        source1459 source2557 source2539 source8191 source19477 ⟨r,hr,dr,by omega⟩).elim
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨eq ▸ hr,?_⟩
  intro t ht dt
  exact (unique 1999 (prime _ p1999).1 (by decide) (by decide) t ht r hr dt dr).trans eq

end Erdos1052.ForcedCore
