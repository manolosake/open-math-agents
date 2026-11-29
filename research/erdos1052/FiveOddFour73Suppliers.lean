import research.erdos1052.FiveOddFour199399Next

/-! Finite possibilities for the first small simple supplier of 73. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 16000 in
theorem five_odd_four_73_supplier_cases {a e r : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (hr : r∈P) (supplies : 73∣r+1) (lower : 1459≤r) :
    r=1459 ∨ r=5839 ∨ r=9343 ∨ 18541≤r := by
  obtain ⟨k,shift⟩ := supplies
  have rp := (prime r hr).1
  have r6 := prime_mod_six_of_no2mod3 rp (lt_of_lt_of_le (by decide) lower) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,r6]
  have rem : k%6=2 := calc
    k%6 = ((73%6)*(k%6))%6 := by rw [show 73%6=1 by decide,one_mul,Nat.mod_mod]
    _ = (73*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr (by omega) shift
  have table : ∀ i : Fin 39, let j := 20+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣j) →
      j=20 ∨ j=80 ∨ j=128 ∨ j=146 ∨ j=218 ∨
      ∃ d∈({5,11,13,41}:Finset ℕ), 1<d ∧ d<73*j-1 ∧ d∣73*j-1 := by
    decide +kernel
  by_cases small : k<254
  · let i : Fin 39 := ⟨(k-20)/6,by omega⟩
    have eq : 20+6*i.val=k := by dsimp [i]; omega
    have options := table i
    simp only [eq] at options
    obtain ⟨close,_,_,_,_,square,_,_⟩ := facts prime (hK5 e) balance
    rcases options blocked with first|second|third|dup|miss|⟨d,_,unit,lt,hdiv⟩
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact (square 73 (by decide) (by decide) (by decide) r hr (by rw [shift,dup]; decide)).elim
    · have m109 := close 109 (by decide) (by decide) (by decide) r hr (by rw [shift,miss]; decide)
      have m11 := close 11 (by decide) (by decide) (by decide) 109 m109 (by decide)
      exact (no2mod3 11 m11 (by decide)).elim
    · have eqr : 73*k-1=r := by omega
      rw [eqr] at lt hdiv
      rcases (Nat.dvd_prime rp).mp hdiv with one|all
      · exact (Nat.lt_irrefl 1 (one ▸ unit)).elim
      · exact (Nat.lt_irrefl r (all ▸ lt)).elim
  · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem binary_period_9343 (prime : Nat.Prime 9343) :
    (2 : ZMod 9343)^4671 = 1 := by
  have sq : (2581 : ZMod 9343)^2 = 2 := by
    change ((2581 : ℕ) : ZMod 9343)^2 = ((2 : ℕ) : ZMod 9343)
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
  have nz : (2581 : ZMod 9343) ≠ 0 := by
    intro h
    exact (by norm_num : ¬9343∣2581) ((ZMod.natCast_eq_zero_iff 2581 9343).mp h)
  rw [←sq,←pow_mul]
  exact @ZMod.pow_card_sub_one_eq_one 9343 ⟨prime⟩ _ nz

set_option maxRecDepth 16000 in
theorem five_odd_four_9343_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (four : 4∣e) (mem : 9343∈P) :
    ∃ r∈P, 9343∣r+1 ∧ 186859≤r := by
  have nb : ¬9343∣2^a+1 :=
    odd_binary_blocked_by_period (m:=4671) (binary_period_9343 (prime _ mem).1)
      (by decide) (by decide)
  have nf : ¬9343∣1+5^e := by
    intro h
    exact (by decide : ¬8∣9343-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime _ mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using h) four)
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have rem := prime_mod_six_of_no2mod3 rp (lt_trans (by decide) greater) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,rem]
  have k6 : k%6=2 := calc
    k%6 = ((9343%6)*(k%6))%6 := by rw [show 9343%6=1 by decide,one_mul,Nat.mod_mod]
    _ = (9343*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have reach : 20≤k := by
    by_contra! small
    have options : k=2 ∨ k=8 ∨ k=14 := by clear shift; omega
    rcases options with rfl|rfl|rfl
    · have eq : r+1=18685+1 := shift
      exact (by norm_num : ¬Nat.Prime 18685) (Nat.succ.inj eq ▸ rp)
    · have eq : r+1=74743+1 := shift
      exact (by norm_num : ¬Nat.Prime 74743) (Nat.succ.inj eq ▸ rp)
    · have eq : r+1=130801+1 := shift
      exact (by norm_num : ¬Nat.Prime 130801) (Nat.succ.inj eq ▸ rp)
  exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 9343 reach)

end Erdos1052.ForcedCore
