import research.erdos1052.FiveOddFourDeepChainSuppliers

/-! A refined gap above the first large supplier of 19477. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_19477_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 19477∣r+1) (lo : 389539≤r) : r=389539 ∨ 623263≤r := by
  have table : ∀ j : Fin 32, j.val%6=2 → 20≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<19477*j.val-1 ∧ d∣19477*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

end Erdos1052.ForcedCore
