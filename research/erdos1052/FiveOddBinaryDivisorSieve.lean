import Mathlib.NumberTheory.LucasPrimality
import research.erdos1052.FiveOddBinary103
import research.erdos1052.FiveOddBinary73
import research.erdos1052.FiveOddDeepShifts

/-! Divisors of the odd binary exponent and the seed primes they exclude. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_binary_divisor_sieve {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) :
    ∀ d, d∣a → d%6=1 := by
  intro d divides
  have d3 : ¬3∣d := fun h => a3 (h.trans divides)
  obtain ⟨k, equation⟩ := divides
  have ⟨dOdd,kOdd⟩ := Nat.odd_mul.mp (equation ▸ odd)
  have notZero : d%3≠0 := fun h => d3 (Nat.dvd_of_mod_eq_zero h)
  by_contra notOne
  have residue : d%6=5 := by
    have := Nat.odd_iff.mp dOdd
    omega
  have decomposition : d=5+6*(d/6) := by omega
  have modulo : (1+(2:ℕ)^d) % 9 = 6 := by
    have period : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
    have congr : 1+(2:ℕ)^d ≡ 6 [MOD 9] := calc
      _ = 1+(2:ℕ)^(5+6*(d/6)) := congrArg (fun n : ℕ => 1+2^n) decomposition
      _ = 1+(2:ℕ)^5*((2:ℕ)^6)^(d/6) := by rw [pow_add, pow_mul]
      _ ≡ 1+(2:ℕ)^5*1^(d/6) [MOD 9] :=
        (Nat.ModEq.refl 1).add ((Nat.ModEq.refl ((2:ℕ)^5)).mul (period.pow _))
      _ ≡ 6 [MOD 9] := by rw [one_pow, mul_one]; decide
    exact congr
  let r := (1+(2:ℕ)^d)/3
  have rMod : r%3=2 := by dsimp [r]; omega
  have rDvd : r∣1+(2:ℕ)^d := ⟨3, by dsimp [r]; omega⟩
  obtain ⟨p, pp, pDvd, pMod⟩ := exists_prime_mod3 r rMod
  have factor := pDvd.trans rDvd
  have p2 : p≠2 := by
    rintro rfl
    have even := Nat.mod_eq_zero_of_dvd factor
    have binaryEven := Nat.two_pow_mod_two_eq_zero.mpr dOdd.pos
    rw [Nat.add_mod, binaryEven] at even
    omega
  have p5 : p∉({5} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    rintro rfl
    exact odd_binary_blocked_by_negative_even_power (p:=5) (m:=2) (by decide) (by decide) dOdd
      (by decide) (by simpa only [Nat.add_comm] using factor)
  have kForm : k=2*(k/2)+1 := by have := Nat.odd_iff.mp kOdd; omega
  have aForm : a=d+2*d*(k/2) := calc
    _ = d*k := equation
    _ = d*(2*(k/2)+1) := congrArg (d * ·) kForm
    _ = _ := by ring
  have aResidue : a%(2*d)=d := by
    rw [aForm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by have := dOdd.pos; omega)
  have lifted := factor.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=d) aResidue)
  obtain ⟨_, seed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  exact no2mod3 p (seed p pp p2 p5 (by simpa only [Nat.add_comm] using lifted)) pMod

private theorem prime_103048097 : Nat.Prime 103048097 := by
  apply lucas_primality _ (3:ZMod 103048097) (by reduce_mod_char)
  intro q qp div
  change q∣103048096 at div
  rw [show 103048096=(2:ℕ)^5*(19*(23*7369)) by decide] at div
  have possible : q=2 ∨ q=19 ∨ q=23 ∨ q=7369 := by
    rcases qp.dvd_mul.mp div with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))
    rcases qp.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 19)).mp h))
    rcases qp.dvd_mul.mp h with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 23)).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq qp (by norm_num : Nat.Prime 7369)).mp h)))
  rcases possible with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

def oddBinaryDivisorObstructionPrimes : Finset ℕ :=
  {536697255019, 1310525788939, 2683869611659, 3276311196019}

theorem five_odd_binary_seed_blocked_by_divisor_sieve {a q : ℕ}
    (sieve : ∀ d, d∣a → d%6=1) (no73 : ¬73∣a) (candidate : q∈oddBinaryDivisorObstructionPrimes) :
    ¬q∣2^a+1 := by
  have excluded {d : ℕ} (bad : d%6≠1) : ¬d∣a := fun h => bad (sieve d h)
  simp only [oddBinaryDivisorObstructionPrimes, Finset.mem_insert, Finset.mem_singleton] at candidate
  rcases candidate with rfl | rfl | rfl | rfl
  · exact no_seed_of_odd_prime_in_order (b:=2) (d:=2879) (m:=62139314)
      (by norm_num) (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)
  · exact no_seed_of_odd_prime_in_order (b:=2) (d:=167) (m:=2615819938)
      (by norm_num) (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)
  · exact no_seed_of_odd_prime_in_order (b:=2) (d:=73) (m:=12255112382)
      (by norm_num) (by decide) no73 (by reduce_mod_char) (by reduce_mod_char; decide)
  · exact no_seed_of_odd_prime_in_order (b:=2) (d:=103048097) (m:=10598)
      prime_103048097 (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)

end Erdos1052.ForcedCore
