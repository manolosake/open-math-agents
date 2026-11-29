import research.erdos1052.FiveOddFourDeepChainAt72949Certificate
import research.erdos1052.FiveOddFour31981Suppliers

/-! The simple supplier of 31981 when 72949 supplies 1459. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_31981_supplied_by_255847_at_72949 {a e : ℕ} {P : Finset ℕ}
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
    255847∈P ∧ ∀ r∈P, 31981∣r+1 → r=255847 := by
  have source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p := ⟨72949,p72949,by decide,by decide⟩
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have p31981 := (five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).1
  obtain ⟨r,hr,dr,lo⟩ := five_odd_four_31981_needs_supplier prime balance odd no2mod3 core fourDvd p31981
  have eq : r=255847 := by
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hr dr lo with small|large
    · exact small
    · exact (five_odd_four_deep_chain_excludes_large_supplier_of_31981_at_72949
        prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
        p72949 source2557 source2539 source8191 source19477 ⟨r,hr,dr,large⟩).elim
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨eq ▸ hr,?_⟩
  intro t ht dt
  exact (unique 31981 (prime _ p31981).1 (by decide) (by decide) t ht r hr dt dr).trans eq

end Erdos1052.ForcedCore
