import research.erdos1052.FiveOddFour46687Suppliers
import research.erdos1052.FiveOddFour62497Suppliers

/-! Cofactor gaps above the larger suppliers of 933739 and 62497. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_933739_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 933739∣r+1) (lower : 7469911≤r) :
    r=7469911 ∨ 119518591≤r := by
  have table : ∀ j : Fin 128, j.val%6=2 → 8≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({7,11,43,199,541}:Finset ℕ),
        1<d ∧ d<933739*j.val-1 ∧ d∣933739*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

theorem five_odd_four_7469911_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 7469911∣r+1) : 239037151≤r := by
  have table : ∀ j : Fin 32, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({7,13,41}:Finset ℕ),
        1<d ∧ d<7469911*j.val-1 ∧ d∣7469911*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr
    (by decide) (by decide) div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_62497_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 62497∣r+1) (lower : 4999759≤r) :
    r=4999759 ∨ 15874237≤r := by
  have table : ∀ j : Fin 254, j.val%6=2 → 80≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=80 ∨ ∃ d∈({5,11,13,53,811}:Finset ℕ),
        1<d ∧ d<62497*j.val-1 ∧ d∣62497*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lower table

theorem five_odd_four_4999759_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 4999759∣r+1) : 39998071≤r := by
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({11}:Finset ℕ),
        1<d ∧ d<4999759*j.val-1 ∧ d∣4999759*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr
    (by decide) (by decide) div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
