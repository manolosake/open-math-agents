import research.erdos1052.FiveOddFour199399Next

/-! Both seed shifts miss 1249 in the four-modulo-eight branch. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 16000 in
theorem five_odd_four_1249_unseeded {a e : ℕ} (odd : Odd a) (four : e%8=4) :
    ¬1249∣2^a+1 ∧ ¬1249∣1+5^e := by
  refine ⟨odd_binary_blocked_by_negative_even_power (m:=78) (by decide +kernel)
    (by decide) odd (by decide),?_⟩
  intro div
  have seed := (ZMod.natCast_eq_zero_iff (1+5^e) 1249).mpr div
  push_cast at seed
  have neg : (5:ZMod 1249)^e = -1 := by linear_combination seed
  have v : e=4*(e/4) := by omega
  rw [v,pow_mul] at neg
  have period : ((5:ZMod 1249)^4)^78 = -1 := by decide +kernel
  have oddIndex : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  have equal : (((5:ZMod 1249)^4)^(e/4))^78 = (((5:ZMod 1249)^4)^78)^(e/4) := by
    calc
      _ = ((5:ZMod 1249)^4)^((e/4)*78) := (pow_mul _ _ _).symm
      _ = ((5:ZMod 1249)^4)^(78*(e/4)) :=
        congrArg (fun n : ℕ => ((5:ZMod 1249)^4)^n) (Nat.mul_comm (e/4) 78)
      _ = _ := pow_mul _ _ _
  rw [neg,period,(by decide : Even (78:ℕ)).neg_one_pow,oddIndex.neg_one_pow] at equal
  exact (by decide : (1:ZMod 1249)≠ -1) equal

set_option maxRecDepth 16000 in
theorem five_odd_four_1249_needs_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (four : e%8=4)
    (core : oddFourCore⊆P) (mem : 1249∈P) :
    ∃ r∈P, 1249∣r+1 ∧ 24979≤r := by
  obtain ⟨nb,nf⟩ := five_odd_four_1249_unseeded odd four
  obtain ⟨r,hr,larger,d⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,d,?_⟩
  obtain ⟨k,shift⟩ := d
  have rp := (prime r hr).1
  have rem := prime_mod_six_of_no2mod3 rp (lt_trans (by decide) larger) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by rw [Nat.add_mod,rem]
  have k6 : k%6=2 := calc
    k%6 = ((1249%6)*(k%6))%6 := by rw [show 1249%6=1 by decide, one_mul, Nat.mod_mod]
    _ = (1249*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) larger) shift
  have reach : 20≤k := by
    by_contra! small
    have options : k=2 ∨ k=8 ∨ k=14 := by
      clear shift
      omega
    rcases options with rfl|rfl|rfl
    · have eq : r+1=2497+1 := shift
      exact (by norm_num : ¬Nat.Prime 2497) (Nat.succ.inj eq ▸ rp)
    · have eq : r+1=9991+1 := shift
      exact (by norm_num : ¬Nat.Prime 9991) (Nat.succ.inj eq ▸ rp)
    · exact blocked 7 (by decide) (by decide)
  exact Nat.le_of_succ_le_succ (by simpa only [←shift] using Nat.mul_le_mul_left 1249 reach)

end Erdos1052.ForcedCore
