import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# The simultaneous 18 and 4 seed classes

The binary seed contributes 13, 37 and 109. The five-power seed contributes
313. Their shifts force six other primes, and their joint divisor ratio
excludes every other simple prime up to 623.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem simple_product_lt {a e : ℕ} {P D : Finset ℕ} (sub : D⊆P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    (∏ p ∈ D, (p+1)) < 2*(∏ p ∈ D, p) := by
  let T := P \ D
  have hs : (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) = ∏ p ∈ P, (p+1) := Finset.prod_sdiff sub
  have hp : (∏ p ∈ T, p)*(∏ p ∈ D, p) = ∏ p ∈ P, p := Finset.prod_sdiff sub
  have hle : (∏ p ∈ T, p) ≤ ∏ p ∈ T, (p+1) := Finset.prod_le_prod' fun p _ => by omega
  have hpos : 0 < (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := by
    apply Nat.mul_pos <;> apply Finset.prod_pos <;> intros <;> omega
  by_contra! bad
  have upper : 2*(∏ p ∈ P, p) ≤ ∏ p ∈ P, (p+1) := by
    calc
      _ = (∏ p ∈ T, p)*(2*(∏ p ∈ D, p)) := by rw [←hp]; ring
      _ ≤ (∏ p ∈ T, (p+1))*(∏ p ∈ D, (p+1)) := Nat.mul_le_mul hle bad
      _ = _ := hs
  have strict : 2^a*5^e < (2^a+1)*(1+5^e) := by
    calc
      2^a*5^e < (2^a+1)*5^e := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
      _ ≤ (2^a+1)*(1+5^e) := Nat.mul_le_mul_left _ (by omega)
  have contra : 2^(a+1)*5^e*(∏ p ∈ P, p) < (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) := by
    calc
      _ = (2^a*5^e)*(2*(∏ p ∈ P, p)) := by rw [pow_succ]; ring
      _ ≤ (2^a*5^e)*(∏ p ∈ P, (p+1)) := Nat.mul_le_mul_left _ upper
      _ < _ := Nat.mul_lt_mul_of_pos_right strict (hs ▸ hpos)
  exact (Nat.lt_irrefl _) (balance ▸ contra)

set_option maxRecDepth 8192 in
theorem five_double_seed_clearance {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (binary : a%36=18) (five : e%8=4) :
    ∀ p : ℕ, p≤623 → (p∈P ↔ p∈({3,7,11,13,19,37,79,109,157,313}:Finset ℕ)) := by
  let S : Finset ℕ := {3,7,11,13,19,37,79,109,157,313}
  obtain ⟨close,fromTwo,_,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have binaryDiv : 1+2^18 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=18) binary
  have fromBinary (q : ℕ) (pr : q.Prime) (neq : q≠2) (q5 : q∉({5}:Finset ℕ))
      (dv : q ∣ 1+2^18) : q∈P := fromTwo q pr neq q5 (dv.trans binaryDiv)
  have h13 := fromBinary 13 (by decide) (by decide) (by decide) (by decide)
  have h37 := fromBinary 37 (by decide) (by decide) (by decide) (by decide)
  have h109 := fromBinary 109 (by decide) (by decide) (by decide) (by decide)
  have fromFiveSeed : 313 ∣ 1+5^e := (show 313 ∣ 1+5^4 by decide).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five)
  have h313 := fromFive 313 (by decide) (by decide) (by decide) fromFiveSeed
  have h7 := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := close 19 (by decide) (by decide) (by decide) 37 h37 (by decide)
  have h11 := close 11 (by decide) (by decide) (by decide) 109 h109 (by decide)
  have h3 := close 3 (by decide) (by decide) (by decide) 11 h11 (by decide)
  have h157 := close 157 (by decide) (by decide) (by decide) 313 h313 (by decide)
  have h79 := close 79 (by decide) (by decide) (by decide) 157 h157 (by decide)
  have sub : S ⊆ P := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  intro p small
  change p∈P ↔ p∈S
  refine ⟨fun hp => ?_,fun hp => sub hp⟩
  by_contra absent
  have grew : insert p S ⊆ P := Finset.insert_subset hp sub
  have bound := simple_product_lt grew balance
  rw [Finset.prod_insert absent,Finset.prod_insert absent] at bound
  rw [show (∏ q ∈ S, (q+1))=1783783981056000 by decide +kernel] at bound
  rw [show (∏ q ∈ S, q)=893322425454459 by decide +kernel] at bound
  omega

set_option maxRecDepth 8192 in
/-- An exponent of 26 modulo 52 collides at 157 with the five-power seed. -/
theorem five_binary26_five4_incompatible {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (five : e%8=4) : a%52≠26 := by
  intro binary
  have binaryDiv : 1+2^26 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=26) binary
  have d157 := (show 157 ∣ 1+2^26 by decide).trans binaryDiv
  have d313 := (show 313 ∣ 1+5^4 by decide).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five)
  obtain ⟨_,_,_,noShift,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  exact noShift 157 (by decide) (by decide) (by decide) d157
    313 (fromFive 313 (by decide) (by decide) (by decide) d313) (by decide)

set_option maxRecDepth 8192 in
/-- The binary seed cannot supply both 13 and 41, which would both supply 7. -/
theorem five_binary30_incompatible {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p)) :
    a%60≠30 := by
  intro terminal
  have binaryDiv : 1+2^30 ∣ 2^a+1 := by
    simpa only [Nat.add_comm 1 (2^a)] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=30) terminal
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have h13 := seed 13 (by decide) (by decide) (by decide) ((show 13 ∣ 1+2^30 by decide).trans binaryDiv)
  have h41 := seed 41 (by decide) (by decide) (by decide) ((show 41 ∣ 1+2^30 by decide).trans binaryDiv)
  exact (by decide : (13:ℕ)≠41) (unique 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))

end Erdos1052.ForcedCore
