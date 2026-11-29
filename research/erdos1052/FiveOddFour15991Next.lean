import research.erdos1052.FiveOddFour5839Next

/-! Supplier gaps above the smaller primes in the 15991 branch. -/

namespace Erdos1052.ForcedCore

private theorem binary_period_15991 (prime : Nat.Prime 15991) :
    (2 : ZMod 15991)^7995 = 1 := by
  have sq : (6635 : ZMod 15991)^2 = 2 := by
    change ((6635 : ℕ) : ZMod 15991)^2 = ((2 : ℕ) : ZMod 15991)
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
  have nz : (6635 : ZMod 15991) ≠ 0 := by
    intro h
    exact (by norm_num : ¬15991∣6635) ((ZMod.natCast_eq_zero_iff 6635 15991).mp h)
  rw [←sq,←pow_mul]
  exact @ZMod.pow_card_sub_one_eq_one 15991 ⟨prime⟩ _ nz

set_option maxRecDepth 16000 in
theorem five_odd_four_15991_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P) (four : 4∣e) (mem : 15991∈P) :
    ∃ r∈P, 15991∣r+1 ∧ (r=31981 ∨ 319819≤r) := by
  have nb : ¬15991∣2^a+1 :=
    odd_binary_blocked_by_period (m:=7995) (binary_period_15991 (prime _ mem).1)
      (by decide) (by decide)
  have nf : ¬15991∣1+5^e := by
    intro h
    exact (by decide : ¬8∣15991-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (lt_trans (by decide) greater) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) greater) shift
  have eqr : 15991*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have table : ∀ j : Fin 20, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=2 ∨ ∃ d∈({19}:Finset ℕ), 1<d ∧ d<15991*j.val-1 ∧ d∣15991*j.val-1 := by
    decide +kernel
  have pform : (15991*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact Or.inl (eqr.symm.trans (by rw [hit]))
  · exact Or.inr (Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 15991 large))

private theorem binary_power_31981 (prime : Nat.Prime 31981) :
    (2 : ZMod 31981)^15990 = -1 := by
  let primeFact : Fact (Nat.Prime 31981) := ⟨prime⟩
  calc
    _ = ((@legendreSym 31981 primeFact 2 : ℤ) : ZMod 31981) :=
      (@legendreSym.eq_pow 31981 primeFact (2:ℤ)).symm
    _ = -1 := by
      rw [@legendreSym.at_two 31981 primeFact (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      change ((-1:ℤ) : ZMod 31981) = -1
      norm_num

set_option maxRecDepth 16000 in
theorem five_odd_four_31981_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (four : 4∣e) (mem : 31981∈P) :
    ∃ r∈P, 31981∣r+1 ∧ 255847≤r := by
  have nb : ¬31981∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=15990) (binary_power_31981 (prime _ mem).1)
      (by decide) odd (by decide)
  have nf : ¬31981∣1+5^e := by
    intro h
    exact (by decide : ¬8∣31981-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have k6 := cofactor_mod_six rp (lt_trans (by decide) greater) (no2mod3 r hr) (by decide) shift
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) greater) shift
  have eqr : 31981*k-1=r := by rw [←shift,Nat.add_sub_cancel]
  have table : ∀ j : Fin 8, j.val%6=2 → (∀ d∈oddFour997BadCofactors, ¬d∣j.val) →
      j.val=0 ∨ ∃ d∈({167}:Finset ℕ), 1<d ∧ d<31981*j.val-1 ∧ d∣31981*j.val-1 := by
    decide +kernel
  have pform : (31981*k-1).Prime := eqr.symm ▸ rp
  rcases certified_cofactor pform k6 blocked table with hit|large
  · exact (by rw [hit] at k6; omega)
  · exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 31981 large)

end Erdos1052.ForcedCore
