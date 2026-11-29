import research.erdos1052.FiveOddFour199399Next
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Supplier gaps above the smaller primes in the 5839 branch. -/

namespace Erdos1052.ForcedCore

theorem cofactor_mod_six {r q k : ℕ} (prime : r.Prime) (large : 3<r) (no2 : r%3≠2)
    (q6 : q%6=1) (shift : r+1=q*k) : k%6=2 := by
  have r6 := prime_mod_six_of_no2mod3 prime large no2
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,r6]
  calc
    k%6 = ((q%6)*(k%6))%6 := by rw [q6,one_mul,Nat.mod_mod]
    _ = (q*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6

theorem five_odd_four_cofactor_cases_for_supplier {a e q r cutoff first : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (hr : r∈P)
    (qmin : 313<q) (q6 : q%6=1) (div : q∣r+1)
    (table : ∀ j : Fin cutoff, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=first ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1) :
    r=q*first-1 ∨ q*cutoff-1≤r := by
  have lower := Nat.le_of_dvd (by omega : 0<r+1) div
  have greater : 313<r := by omega
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp ((show 3<313 by decide).trans greater) (no2mod3 r hr) q6 shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    greater shift
  have eqr : q*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have pform : (q*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact Or.inl (eqr.symm.trans (by rw [hit]))
  · rw [←eqr]
    exact Or.inr (Nat.sub_le_sub_right (Nat.mul_le_mul_left q large) 1)

theorem five_odd_four_supplier_with_cofactor_cases {a e q cutoff first : ℕ} {P C : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (mem : q∈P)
    (qmin : 313<q) (q6 : q%6=1) (nb : ¬q∣2^a+1) (nf : ¬q∣1+5^e)
    (table : ∀ j : Fin cutoff, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=first ∨ ∃ d∈C, 1<d ∧ d<q*j.val-1 ∧ d∣q*j.val-1) :
    ∃ r∈P, q∣r+1 ∧ (r=q*first-1 ∨ q*cutoff-1≤r) := by
  obtain ⟨r,hr,_,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  exact ⟨r,hr,div,five_odd_four_cofactor_cases_for_supplier prime balance no2mod3 core hr qmin q6 div table⟩

theorem five_odd_four_no_binary_seed_of_square_root {p a m : ℕ} (pp : p.Prime) (x : ZMod p)
    (sq : x^2=2) (nz : x≠0) (exp : 2*m=p-1) (odd : Odd m) (distinct : (-1:ZMod p)≠1) :
    ¬p∣2^a+1 := by
  apply odd_binary_blocked_by_period (m:=m) _ odd distinct
  rw [←sq,←pow_mul,exp]
  exact @ZMod.pow_card_sub_one_eq_one p ⟨pp⟩ x nz

private theorem binary_period_5839 (prime : Nat.Prime 5839) :
    (2 : ZMod 5839)^2919 = 1 := by
  have sq : (1225 : ZMod 5839)^2 = 2 := by
    change ((1225 : ℕ) : ZMod 5839)^2 = ((2 : ℕ) : ZMod 5839)
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
  have nz : (1225 : ZMod 5839) ≠ 0 := by
    intro h
    exact (by norm_num : ¬5839∣1225) ((ZMod.natCast_eq_zero_iff 1225 5839).mp h)
  rw [←sq,←pow_mul]
  exact @ZMod.pow_card_sub_one_eq_one 5839 ⟨prime⟩ _ nz

set_option maxRecDepth 16000 in
theorem five_odd_four_5839_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e) (mem : 5839∈P) :
    ∃ r∈P, 5839∣r+1 ∧ (r=11677 ∨ 467119≤r) := by
  have nb : ¬5839∣2^a+1 :=
    odd_binary_blocked_by_period (m:=2919) (binary_period_5839 (prime _ mem).1)
      (by decide) (by decide)
  have nf : ¬5839∣1+5^e := by
    intro h
    exact (by decide : ¬8∣5839-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (lt_trans (by decide) greater) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) greater) shift
  have eqr : 5839*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have table : ∀ j : Fin 80, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({7,13,17}:Finset ℕ), 1<d ∧ d<5839*j.val-1 ∧ d∣5839*j.val-1 := by
    decide +kernel
  have pform : (5839*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact Or.inl (eqr.symm.trans (by rw [hit]))
  · exact Or.inr (Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 5839 large))

private theorem binary_power_11677 (prime : Nat.Prime 11677) :
    (2 : ZMod 11677)^5838 = -1 := by
  let primeFact : Fact (Nat.Prime 11677) := ⟨prime⟩
  calc
    _ = ((@legendreSym 11677 primeFact 2 : ℤ) : ZMod 11677) :=
      (@legendreSym.eq_pow 11677 primeFact (2:ℤ)).symm
    _ = -1 := by
      rw [@legendreSym.at_two 11677 primeFact (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((-1:ℤ) : ZMod 11677) = -1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_11677_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (four : 4∣e) (mem : 11677∈P) :
    ∃ r∈P, 11677∣r+1 ∧ 934159≤r := by
  have nb : ¬11677∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=5838) (binary_power_11677 (prime _ mem).1)
      (by decide) odd (by decide)
  have nf : ¬11677∣1+5^e := by
    intro h
    exact (by decide : ¬8∣11677-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (lt_trans (by decide) greater) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) greater) shift
  have eqr : 11677*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have table : ∀ j : Fin 80, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({5,7,11,37,409}:Finset ℕ), 1<d ∧ d<11677*j.val-1 ∧ d∣11677*j.val-1 := by
    decide +kernel
  have pform : (11677*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact (by rw [hit] at k6; omega)
  · exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 11677 large)

end Erdos1052.ForcedCore
