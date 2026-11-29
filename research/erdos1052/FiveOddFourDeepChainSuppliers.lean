import research.erdos1052.FiveOddFour5839Next

/-! Cofactor gaps that sharpen the weighted bounds for four large suppliers. -/

namespace Erdos1052.ForcedCore

theorem five_odd_four_refined_high_supplier_cases {a e q r first cutoff : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P) (rmin : 313<r)
    (qpos : 0<q) (q6 : q%6=1) (div : q∣r+1) (lo : q*first-1≤r)
    (table : ∀ j : Fin cutoff, j.val%6=2 → first≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=first ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1) : r=q*first-1 ∨ q*cutoff-1≤r := by
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (by omega) (no2mod3 r hr) q6 shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr rmin shift
  have eqr : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have lowK : first≤k := by
    by_contra! lt
    have strict := Nat.mul_lt_mul_of_pos_left lt qpos
    omega
  by_cases small : k<cutoff
  · rcases table ⟨k,small⟩ k6 lowK blocked with hit|⟨d,_,unit,lt,dd⟩
    · change k=first at hit
      exact Or.inl (eqr.symm.trans (by rw [hit]))
    · rw [eqr] at lt dd
      rcases (Nat.dvd_prime rp).mp dd with one|same
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (same ▸ lt)).elim
  · rw [←eqr]
    exact Or.inr (Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega)) 1)

private theorem given_supplier_floor {a e q r cut : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (qmin : 313<q) (q6 : q%6=1) (cut6 : cut%6=2) (div : q∣r+1)
    (sparse : ∀ i : Fin (cut/6), let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) → ∃ d∈C, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) : q*cut-1≤r := by
  have table : ∀ j : Fin cut, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1 := by
    intro j mod excluded
    let i : Fin (cut/6) := ⟨j.val/6,by omega⟩
    have repr : 2+6*i.val=j.val := by dsimp [i]; omega
    exact Or.inr (by simpa only [repr] using sparse i (by simpa only [repr] using excluded))
  rcases five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr qmin q6 div table with hit|large
  · exact (((prime r hr).1.ne_zero) (by simpa using hit)).elim
  · exact large

set_option maxRecDepth 16000 in
theorem five_odd_four_1459_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1459∣r+1) (lo : 46687≤r) : r=46687 ∨ 72949≤r := by
  have table : ∀ j : Fin 50, j.val%6=2 → 32≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=32 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<1459*j.val-1 ∧ d∣1459*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_2557_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 2557∣r+1) (lo : 127849≤r) : r=127849 ∨ 526741≤r := by
  have table : ∀ j : Fin 206, j.val%6=2 → 50≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({5,7,13,29,337}:Finset ℕ), 1<d ∧ d<2557*j.val-1 ∧ d∣2557*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_2539_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 2539∣r+1) (lo : 126949≤r) : r=126949 ∨ 324991≤r := by
  have table : ∀ j : Fin 128, j.val%6=2 → 50≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈({7}:Finset ℕ), 1<d ∧ d<2539*j.val-1 ∧ d∣2539*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_8191_refined_high_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 8191∣r+1) (lo : 163819≤r) : r=163819 ∨ 262111≤r := by
  have table : ∀ j : Fin 32, j.val%6=2 → 20≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=20 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<8191*j.val-1 ∧ d∣8191*j.val-1 := by
    decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr (by omega) (by decide) (by decide) div lo table

set_option maxRecDepth 16000 in
theorem five_odd_four_46687_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 46687∣r+1) : 933739≤r := by
  have table : ∀ i : Fin 3, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) →
      ∃ d∈({5,7}:Finset ℕ), 1<d ∧ d<46687*k-1 ∧ d∣46687*k-1 := by decide +kernel
  exact given_supplier_floor (cut:=20) prime balance no2mod3 core hr (by decide) (by decide) (by decide) div table

set_option maxRecDepth 16000 in
theorem five_odd_four_127849_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 127849∣r+1) : 15597577≤r := by
  have table : ∀ i : Fin 20, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) →
      ∃ d∈({7,13,23,673}:Finset ℕ), 1<d ∧ d<127849*k-1 ∧ d∣127849*k-1 := by decide +kernel
  exact given_supplier_floor (cut:=122) prime balance no2mod3 core hr (by decide) (by decide) (by decide) div table

set_option maxRecDepth 16000 in
theorem five_odd_four_126949_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 126949∣r+1) : 40623679≤r := by
  have table : ∀ i : Fin 53, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) →
      ∃ d∈({5,7,13,17,23,29,31,61,127,137,743,967,1151}:Finset ℕ), 1<d ∧ d<126949*k-1 ∧ d∣126949*k-1 := by decide +kernel
  exact given_supplier_floor (cut:=320) prime balance no2mod3 core hr (by decide) (by decide) (by decide) div table

set_option maxRecDepth 16000 in
theorem five_odd_four_163819_supplier_floor {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 163819∣r+1) : 65199961≤r := by
  have table : ∀ i : Fin 66, let k := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣k) →
      ∃ d∈({5,7,11,13,19,23,47,53,67,167,241,787}:Finset ℕ), 1<d ∧ d<163819*k-1 ∧ d∣163819*k-1 := by decide +kernel
  exact given_supplier_floor (cut:=398) prime balance no2mod3 core hr (by decide) (by decide) (by decide) div table

set_option maxRecDepth 16000 in
theorem five_odd_four_1459_further_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (div : 1459∣r+1) (lo : 72949≤r) : r=72949 ∨ 116719≤r := by
  have table : ∀ j : Fin 80, j.val%6=2 → 50≤j.val → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=50 ∨ ∃ d∈(∅:Finset ℕ), 1<d ∧ d<1459*j.val-1 ∧ d∣1459*j.val-1 := by decide +kernel
  exact five_odd_four_refined_high_supplier_cases prime balance no2mod3 core hr
    (by omega) (by decide) (by decide) div lo table

end Erdos1052.ForcedCore
