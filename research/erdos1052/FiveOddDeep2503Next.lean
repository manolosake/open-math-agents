import research.erdos1052.FiveOddDeep2503Suppliers

/-! The next simple supplier after one of the two smaller suppliers of 2503. -/

namespace Erdos1052.ForcedCore

theorem five_odd_deep_small_2503_supplier_next {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1)) = 2^(a+1)*5^e*(∏ q∈P,q))
    (no2mod3 : ∀ q∈P,q%3≠2) (odd : Odd a) (deep : 2^9∣e)
    (hp : p∈P) (choice : p=20023 ∨ p=125149) :
    ∃ r∈P, p∣r+1 ∧ 8*p-1≤r := by
  obtain ⟨nb,nf⟩ := five_odd_deep_small_2503_suppliers_unseeded odd deep choice
  obtain ⟨r,hr,greater,div⟩ := five_simple_supplier_from_seed_exclusion prime balance hp nb nf
  refine ⟨r,hr,div,?_⟩
  obtain ⟨k,shift⟩ := div
  have pr := (prime r hr).1
  have rOdd := Nat.odd_iff.mp (pr.odd_of_ne_two (prime r hr).2)
  have psize : 3<p := by rcases choice with eq|eq <;> omega
  have no0 : r%3≠0 := by
    intro zero
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r3 : r%3=1 := by have := no2mod3 r hr; omega
  have table : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := table ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans rOdd)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans r3)
  change r%6=1 at r6
  have p6 : p%6=1 := by rcases choice with rfl|rfl <;> decide
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (shift ▸ rfl)
  rw [p6] at collect
  have k6 : k%6=2 := by omega
  by_contra! tooSmall
  have kmin : k<8 := by
    by_contra! le
    have larger := Nat.mul_le_mul_left p le
    omega
  have k2 : k=2 := by omega
  have divisible : (p*2-1).Prime := by
    have same : p*2-1=r := by rw [k2] at shift; omega
    rwa [same]
  rcases choice with rfl|rfl
  · have no : ¬Nat.Prime 40045 := by norm_num
    exact no divisible
  · have no : ¬Nat.Prime 250297 := by norm_num
    exact no divisible

end Erdos1052.ForcedCore
