import research.erdos1052.FiveLowSeedParity

/-!
# Exponent budgets when 13 comes from the five-power seed

The binary seed cannot introduce a second contribution to 13 or 7.
At 229, simultaneous binary factors 229 and 457 would use two copies.
The remaining valuation of 5 in the binary seed is exactly one.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)

theorem five_terminal_seed_thirteen {e : ℕ} (terminal : e%4=2) :
    13 ∣ 1+5^e :=
  (show 13 ∣ 1+5^2 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) terminal)

private theorem terminal_seed_forces {a d r : ℕ} (low : a%4=2) (odd : Odd d) (div : d∣a)
    (witness : r ∣ 1+2^(2*d)) : r ∣ 2^a+1 := by
  rw [Nat.add_comm (2^a) 1]
  exact witness.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d)
    (mod_of_dvd_two_mod_four div (Nat.odd_iff.mp odd) low))

set_option maxRecDepth 12000 in
theorem five_terminal_binary_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) : ¬3∣a ∧ ¬5∣a ∧ ¬19∣a := by
  obtain ⟨_,seed,unique,noTwoShift,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have d13 := five_terminal_seed_thirteen terminal
  have h13 := fromFive 13 (by decide) (by decide) (by decide) d13
  refine ⟨?_,?_,?_⟩
  · intro div
    have binary : 13 ∣ 2^a+1 := terminal_seed_forces low (d:=3) (by decide) div (by decide)
    have both := Nat.mul_dvd_mul binary d13
    exact S_sq prime (hK5 e) balance (by decide : Nat.Prime 13) (by decide) (by decide)
      (both.trans (dvd_mul_right _ _))
  · intro div
    have binary : 41 ∣ 2^a+1 := terminal_seed_forces low (d:=5) (by decide) div (by decide)
    have h41 := seed 41 (by decide) (by decide) (by decide) binary
    exact (by decide : (13:ℕ) ≠ 41)
      (unique 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))
  · intro div
    have binary : 229 ∣ 2^a+1 := terminal_seed_forces low (d:=19) (by decide) div (by norm_num)
    have binary' : 457 ∣ 2^a+1 := terminal_seed_forces low (d:=19) (by decide) div (by norm_num)
    have h457 := seed 457 (by decide) (by decide) (by decide) binary'
    exact noTwoShift 229 (by decide) (by decide) (by decide) binary 457 h457 (by decide)

private theorem balance_factorization {a e c : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (absent : c ∉ P) :
    (2^a+1).factorization c + (1+5^e).factorization c +
      ∑ p ∈ P, (p+1).factorization c =
    (2^(a+1)).factorization c + (5^e).factorization c := by
  have raw := congrArg (fun n : ℕ => n.factorization c) balance
  have sp : ∀ p ∈ P, (p+1) ≠ 0 := fun p _ => by omega
  have pp : ∀ p ∈ P, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
  have zs : (∏ p ∈ P, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr sp
  have zp : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr pp
  have lhs₁ : 2^a+1 ≠ 0 := by positivity
  have lhs₂ : 1+5^e ≠ 0 := by positivity
  have rhs₁ : (2:ℕ)^(a+1) ≠ 0 := by positivity
  have rhs₂ : (5:ℕ)^e ≠ 0 := by positivity
  simp only [Nat.factorization_mul (mul_ne_zero lhs₁ lhs₂) zs, Nat.factorization_mul lhs₁ lhs₂,
    Nat.factorization_mul (mul_ne_zero rhs₁ rhs₂) zp, Nat.factorization_mul rhs₁ rhs₂,
    Finsupp.add_apply, Nat.factorization_prod_apply sp, Nat.factorization_prod_apply pp] at raw
  have zero : ∑ p ∈ P, p.factorization c = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have ne : p≠c := fun eq => absent (eq ▸ hp)
    simp [(prime p hp).1.factorization,ne]
  simpa only [zero,add_zero] using raw

set_option maxRecDepth 12000 in
theorem five_terminal_exponent_budgets {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) :
    (∑ p ∈ P, (p+1).factorization 2) = a ∧
      1 + ∑ p ∈ P, (p+1).factorization 5 = e := by
  obtain ⟨_,noFive,_⟩ := five_terminal_binary_sieve prime balance low terminal
  have noTwo : 2∉P := fun h => (prime 2 h).2 rfl
  have binOdd : ¬2∣2^a+1 := fun h => (by decide : ¬2∣1)
    ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp h)
  have fiveOne : (1+5^e).factorization 2=1 := by
    have powEq := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
    rw [one_pow] at powEq
    change 5^e%4=1 at powEq
    have le1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0)).mp
      (show 2^1∣1+5^e by change 2 ∣ 1+5^e; omega)
    have ge1 := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+5^e≠0) (k:=2)).mpr
      (show ¬2^2∣1+5^e by change ¬4∣1+5^e; omega)
    omega
  have binFive : (2^a+1).factorization 5=1 := by
    have half : Odd (a/2) := Nat.odd_iff.mpr (by omega)
    have halfNoFive : ¬5∣a/2 := by omega
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have val := padicValNat.pow_add_pow (p:=5) (x:=4) (y:=1) (by decide) (by decide) (by decide) half
    have power : 4^(a/2)=2^a := by rw [show 4=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    have self : padicValNat 5 5 = 1 := (Nat.factorization_def 5 Nat.prime_five).symm.trans
      Nat.prime_five.factorization_self
    rw [one_pow,power,show 4+1=5 by decide,self,padicValNat.eq_zero_of_not_dvd halfNoFive,add_zero] at val
    exact (Nat.factorization_def _ Nat.prime_five).trans val
  have fiveNondiv : ¬5∣1+5^e := fun h => (by decide : ¬5∣1)
    ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : e≠0))).mp h)
  have b2 := balance_factorization prime balance noTwo
  have b5 := balance_factorization prime balance five_absent
  rw [Nat.factorization_eq_zero_of_not_dvd binOdd,fiveOne,Nat.prime_two.factorization_pow,
    Nat.prime_five.factorization_pow] at b2
  rw [binFive,Nat.factorization_eq_zero_of_not_dvd fiveNondiv,Nat.prime_two.factorization_pow,
    Nat.prime_five.factorization_pow] at b5
  simp only [Finsupp.single_apply, show (5:ℕ)≠2 by decide, show (2:ℕ)≠5 by decide,
    if_false, if_true, add_zero,zero_add] at b2 b5
  exact ⟨by omega,b5⟩

end Erdos1052.ForcedCore
