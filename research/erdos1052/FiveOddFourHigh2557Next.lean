import research.erdos1052.FiveOddFourHigh2557Certificate
import research.erdos1052.FiveOddFour2539Next

/-! The required prime 2539 and its supplier in the large-2557 branch. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_2539_support_with_large_2557_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p) :
    2539∈P ∧ (∀ r∈P, 127∣r+1 → r=2539) ∧
      ∃ r∈P, 2539∣r+1 ∧ (r=5077 ∨ 126949≤r) := by
  have p2539 := five_odd_four_997_forces_2539_with_large_2557_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨p2539,?_,five_odd_four_2539_supplier_cases prime balance a3 fourDvd no2mod3 core p2539⟩
  intro r hr div
  exact unique 127 (by norm_num) (by decide) (by decide) r hr 2539 p2539 div (by decide)

end Erdos1052.ForcedCore
