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

set_option maxRecDepth 16000 in
theorem five_odd_four_19477_next_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 19477∣r+1) (lo : 623263≤r) : r=623263 ∨ 12192601≤r := by
  have table : ∀ j : Fin 626, j.val%6=2 → 32≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=32 ∨ ∃ d∈({5,7,11,13,17,19,23,29,53,61,83,251,877,1039,1103}:Finset ℕ),
        1<d ∧ d<19477*j.val-1 ∧ d∣19477*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

theorem five_odd_four_623263_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 623263∣r+1) : 4986103≤r := by
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5}:Finset ℕ), 1<d ∧ d<623263*j.val-1 ∧ d∣623263*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
