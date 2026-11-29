import research.erdos1052.FiveOddFour997Next

/-! A large required successor when 199399 supplies 997. -/

namespace Erdos1052.ForcedCore

private theorem odd_order_period (prime : Nat.Prime 199399) :
    (2 : ZMod 199399)^99699 = 1 := by
  have square : (167391 : ZMod 199399)^2 = 2 := by
    change ((167391 : ℕ) : ZMod 199399)^2 = ((2 : ℕ) : ZMod 199399)
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by norm_num)
  have rootNonzero : (167391 : ZMod 199399) ≠ 0 := by
    intro zero
    exact (by norm_num : ¬199399∣167391)
      ((ZMod.natCast_eq_zero_iff 167391 199399).mp zero)
  rw [← square, ← pow_mul]
  exact @ZMod.pow_card_sub_one_eq_one 199399 ⟨prime⟩ _ rootNonzero

theorem prime_mod_six_of_no2mod3 {r : ℕ} (prime : r.Prime) (large : 3<r)
    (no2mod3 : r%3≠2) : r%6=1 := by
  have rOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have no0 : r%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp
      (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r3 : r%3=1 := by omega
  have table : ∀ j : Fin 6, j.val%2=1 → j.val%3=1 → j.val=1 := by decide
  exact table ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans rOdd)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans r3)

set_option maxRecDepth 16000 in
theorem five_odd_four_199399_needs_large_supplier {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (core : oddFourCore⊆P)
    (four : 4∣e) (mem : 199399∈P) :
    ∃ r∈P, 199399∣r+1 ∧ 29112253≤r := by
  have nb : ¬199399∣2^a+1 :=
    odd_binary_blocked_by_period (m:=99699) (odd_order_period (prime 199399 mem).1) (by decide) (by decide)
  have nf : ¬199399∣1+5^e := by
    intro hf
    exact (by decide : ¬8∣199399-1)
      (five_power_order_divisor (b:=5) (v:=2) (prime 199399 mem).1 (by decide)
        (by simpa only [Nat.add_comm 1 (5^e)] using hf) four)
  obtain ⟨r,hr,larger,div⟩ := five_simple_supplier_from_seed_exclusion prime balance mem nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have rp := (prime r hr).1
  have rem := prime_mod_six_of_no2mod3 rp (lt_trans (by decide) larger) (no2mod3 r hr)
  have sum6 : (r+1)%6=2 := by
    rw [Nat.add_mod, rem]
  have k6 : k%6=2 := calc
    k%6 = ((199399%6)*(k%6))%6 := by
      rw [show 199399%6=1 by decide, one_mul, Nat.mod_mod]
    _ = (199399*k)%6 := (Nat.mul_mod _ _ _).symm
    _ = (r+1)%6 := by rw [shift]
    _ = 2 := sum6
  have blocked := five_odd_four_997_cofactor_exclusions prime balance no2mod3 core hr
    (lt_trans (by decide) larger) shift
  have eqr : 199399*k-1=r := by rw [← shift, Nat.add_sub_cancel]
  have certificate : ∀ i : Fin 24, let j := 2+6*i.val
      (∀ d∈oddFour997BadCofactors, ¬d∣j) →
      ∃ d∈({7,11,13,17,47,103}:Finset ℕ), 1<d ∧ d<199399*j-1 ∧ d∣199399*j-1 := by
    decide +kernel
  have kMin : 146≤k := by
    clear shift
    by_contra! small
    let i : Fin 24 := ⟨k/6, by omega⟩
    have same : 2+6*i.val=k := by dsimp [i]; omega
    have witness := certificate i
    simp only [same] at witness
    obtain ⟨c,_,lo,hi,div⟩ := witness blocked
    rw [eqr] at hi div
    rcases (Nat.dvd_prime rp).mp div with one|whole
    · exact (Nat.lt_irrefl 1) (one ▸ lo)
    · exact (Nat.lt_irrefl r) (whole ▸ hi)
  have reach := Nat.mul_le_mul_left 199399 kMin
  exact Nat.le_of_succ_le_succ (by simpa only [← shift] using reach)

end Erdos1052.ForcedCore
