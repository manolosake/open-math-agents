import research.erdos1052.FiveOddFourDeepChainSuppliers

/-! Cofactor bounds above 72949 and its smallest possible supplier. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_72949_supplier_options {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 72949∣r+1) : r=145897 ∨ 10650553≤r := by
  have table : ∀ j : Fin 146, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({7,11,13,71,131,223,739}:Finset ℕ), 1<d ∧ d<72949*j.val-1 ∧ d∣72949*j.val-1 := by
    decide +kernel
  exact five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide) div table

set_option maxRecDepth 16000 in
theorem five_odd_four_145897_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 145897∣r+1) : 2917939≤r := by
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,109}:Finset ℕ), 1<d ∧ d<145897*j.val-1 ∧ d∣145897*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
