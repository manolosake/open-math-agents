import research.erdos1052.FiveOddFourHigh1459Certificate
import research.erdos1052.FiveOddFour1999Suppliers

/-! The simple supplier of 1999 when 1459 has a large supplier. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_1999_supplier_cases_with_large_1459_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p) :
    ∃ r∈P, 1999∣r+1 ∧ (r=15991 ∨ r=39979 ∨ 639679≤r) := by
  have p1999 := five_odd_four_997_forces_1999_with_large_1459_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  exact five_odd_four_1999_supplier_cases_with_fixed_73 prime balance no2mod3 core fourDvd p1459
    (by decide) (by decide) p1999

end Erdos1052.ForcedCore
