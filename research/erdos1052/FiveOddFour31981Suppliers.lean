import research.erdos1052.FiveOddFourDeepChainSuppliers

/-! Cofactor gaps for suppliers of 31981 and 255847. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_31981_refined_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 31981∣r+1) (lo : 255847≤r) : r=255847 ∨ 1023391≤r := by
  have table : ∀ j : Fin 32, j.val%6=2 → 8≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=8 ∨ ∃ d∈({37}:Finset ℕ), 1<d ∧ d<31981*j.val-1 ∧ d∣31981*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_255847_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 255847∣r+1) : 52704481≤r := by
  have table : ∀ j : Fin 206, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,13,19,23,109,211,1277,1787}:Finset ℕ),
        1<d ∧ d<255847*j.val-1 ∧ d∣255847*j.val-1 := by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide) div
    table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_31981_next_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 31981∣r+1) (lo : 1023391≤r) : r=1023391 ∨ 4093567≤r := by
  have table : ∀ j : Fin 128, j.val%6=2 → 32≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=32 ∨ ∃ d∈({7,197}:Finset ℕ), 1<d ∧ d<31981*j.val-1 ∧ d∣31981*j.val-1 :=
    by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

theorem five_odd_four_1023391_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1023391∣r+1) : 20467819≤r := by
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({11,13}:Finset ℕ), 1<d ∧ d<1023391*j.val-1 ∧ d∣1023391*j.val-1 :=
    by decide +kernel
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr (by decide) (by decide)
    div table with zero|large
  · exact (((prime r hr).1.ne_zero) (by simpa using zero)).elim
  · exact large

end Erdos1052.ForcedCore
