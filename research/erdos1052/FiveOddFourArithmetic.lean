import research.erdos1052.FiveOddDeepShifts

/-!
# Simple suppliers in the four-modulo-eight case

The excluded divisor 3 of the exponent of 5 permits a stronger branch
analysis for the suppliers of 73 and 1993.
-/

namespace Erdos1052.ForcedCore

private theorem five_seed_blocked_by_three {p m e : ℕ} (different : (5:ZMod p)^m ≠ 1)
    (cube : ((5:ZMod p)^m)^3 = 1) (noThree : ¬3∣e) : ¬p∣1+5^e := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have order : orderOf ((5:ZMod p)^m) = 3 := by
    simpa using (orderOf_eq_prime_pow (p:=3) (n:=0) (x:=(5:ZMod p)^m)
      (by simpa using different) (by simpa using cube))
  intro div
  have cast := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr div
  push_cast at cast
  have neg : (5:ZMod p)^e = -1 := by linear_combination cast
  have even : (5:ZMod p)^(2*e)=1 := by rw [mul_comm,pow_mul,neg]; norm_num
  have raised : ((5:ZMod p)^m)^(2*e)=1 := by
    rw [←pow_mul,mul_comm,pow_mul,even,one_pow]
  have divides := orderOf_dvd_of_pow_eq_one raised
  rw [order] at divides
  exact noThree (by omega)

private theorem five_seed_blocked_by_four {p e : ℕ} (pp : p.Prime) (p2 : p≠2)
    (small : ¬8∣p-1) (four : 4∣e) : ¬p∣1+5^e :=
  fun div => small (five_power_order_divisor (v:=2) pp p2
    (by simpa only [Nat.add_comm 1 (5^e)] using div : p∣5^e+1) four)

private theorem five_odd_simple_supplier {a e p : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P, q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*5^e*(∏ q ∈ P, q))
    (no2mod3 : ∀ q∈P, q%3≠2) (hp : p∈P) (pmin : 313<p) (pmod : p%6=1)
    (noTwo : ¬p∣2^a+1) (noFive : ¬p∣1+5^e) :
    ∃ r∈P, ∃ k : ℕ, r+1=p*k ∧ k%6=2 := by
  have pp := (prime p hp).1
  have rhs : p ∣ 2^(a+1)*5^e*(∏ q ∈ P, q) :=
    (Finset.dvd_prod_of_mem (fun q => q) hp).mul_left _
  rw [←balance] at rhs
  rcases pp.dvd_mul.mp rhs with d|d
  · rcases pp.dvd_mul.mp d with bin|five
    · exact (noTwo bin).elim
    · exact (noFive five).elim
  obtain ⟨r,hr,rd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp d
  have lo := Nat.le_of_dvd (by omega : 0<r+1) rd
  obtain ⟨k,eq⟩ := rd
  have rc := (prime r hr).1
  have r3 : r%3≠0 := fun h => by
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rc).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have mod3 : r%3=1 := by have := no2mod3 r hr; omega
  have oddR := Nat.odd_iff.mp (rc.odd_of_ne_two (prime r hr).2)
  have residues : ∀ i : Fin 6, i.val%2=1 → i.val%3=1 → i.val=1 := by decide
  have r6 := residues ⟨r%6,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 2∣6)).trans oddR)
    ((Nat.mod_mod_of_dvd r (by decide : 3∣6)).trans mod3)
  change r%6=1 at r6
  have collect : (p%6*(k%6))%6=(r+1)%6 := (Nat.mul_mod _ _ _).symm.trans (eq ▸ rfl)
  rw [pmod] at collect
  exact ⟨r,hr,k,eq,by omega⟩

set_option maxRecDepth 12000 in
theorem five_odd_four_required_exterior {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (four : 4∣e) (noThree : ¬3∣e) :
    ∀ c ∈ ({61,73,103,127,199}:Finset ℕ), ∃ r∈P, r∉({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ∧
      c∣r+1 ∧ (c=61 → 487≤r) ∧ (c=73 → 1459≤r) ∧ (c=103 → 823≤r) ∧
      (c=127 → 2539≤r) ∧ (c=199 → 397≤r) := by
  apply five_odd_exterior_of_seed_exclusion prime balance no2mod3 core odd
  intro c hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_three (m:=24) (by decide +kernel) (by decide +kernel) noThree
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four
  · exact five_seed_blocked_by_four (by decide) (by decide) (by decide) four

set_option maxRecDepth 12000 in
theorem five_odd_four_next_997 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (four : 4∣e) (hp : 997∈P) :
    ∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r) := by
  have noTwo : ¬997∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=166) (by decide +kernel) (by decide) odd (by decide)
  have noFive : ¬997∣1+5^e :=
    five_seed_blocked_by_four (by decide +kernel) (by decide) (by decide) four
  obtain ⟨r,hr,k,shift,mod6⟩ :=
    five_odd_simple_supplier prime balance no2mod3 hp (by decide) (by decide) noTwo noFive
  have lowK : 2≤k := by omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
  have rp : (997*k-1).Prime := (show r=997*k-1 by omega) ▸ (prime r hr).1
  refine ⟨r,hr,k,shift,mod6,?_⟩
  rcases table_997 rp mod6 exc with first|large <;> omega

private theorem five_odd_four_excludes_97 {a e : ℕ} {P : Finset ℕ}
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (hp : 997∈P) (hq : 1993∈P) : 97∉P := by
  intro h
  have sub : ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P :=
    Finset.insert_subset h (Finset.insert_subset hq (Finset.insert_subset hp core))
  have bound := simple_product_lt sub balance
  exact (by decide +kernel : ¬(∏ p ∈ ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ), (p+1)) <
    2*(∏ p ∈ ({97,1993,997,3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ), p)) bound

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3500000 in
private theorem table_1993 {k : ℕ} (kp : (1993*k-1).Prime) (m : k%6=2)
    (out : ∀ d∈({97,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197}:Finset ℕ), ¬d∣k) :
    k=326 ∨ 386≤k := by
  apply certified_cofactor (D:={97,7,13,19,31,37,79,157,11,17,23,29,41,43,47,53,59,67,71,83,89,101,107,113,131,137,149,167,173,179,191,197})
    (C:={5,7,11,13,17,23,41,71,107,109,157,491}) kp m out
  decide +kernel

set_option maxRecDepth 12000 in
theorem five_odd_four_next_1993 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (no2mod3 : ∀ p∈P, p%3≠2) (core : ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}:Finset ℕ) ⊆ P)
    (odd : Odd a) (noThree : ¬3∣e) (hp : 997∈P) (hq : 1993∈P) :
    ∃ r∈P, ∃ k : ℕ, r+1=1993*k ∧ k%6=2 ∧ (r=649717 ∨ 769297≤r) := by
  have noTwo : ¬1993∣2^a+1 :=
    odd_binary_blocked_by_negative_even_power (m:=498) (by decide +kernel) (by decide) odd (by decide)
  have noFive : ¬1993∣1+5^e :=
    five_seed_blocked_by_three (m:=664) (by decide +kernel) (by decide +kernel) noThree
  obtain ⟨r,hr,k,shift,mod6⟩ :=
    five_odd_simple_supplier prime balance no2mod3 hq (by decide) (by decide) noTwo noFive
  have lowK : 2≤k := by omega
  have exc := five_odd_shift_exclusions prime balance no2mod3 core hr (by omega) shift
  have rp : (1993*k-1).Prime := (show r=1993*k-1 by omega) ▸ (prime r hr).1
  have no97 : ¬97∣k := by
    intro div
    have factor : 97∣r+1 := shift ▸ dvd_mul_of_dvd_right div 1993
    obtain ⟨close,_,_,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) balance
    exact five_odd_four_excludes_97 balance core hp hq (close 97 (by decide) (by decide) (by decide) r hr factor)
  refine ⟨r,hr,k,shift,mod6,?_⟩
  have all := table_1993 rp mod6 (by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl|mem
    · exact no97
    · exact exc d mem)
  rcases all with first|large <;> omega

end Erdos1052.ForcedCore
