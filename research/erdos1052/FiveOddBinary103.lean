import research.erdos1052.FiveTerminalSeededSupplier
import Mathlib.Tactic.ReduceModChar

/-! An obstruction to a factor of 103 in the odd binary exponent.

The divisor of `2^103+1` is listed in Table 1 of Brillhart, Lehmer and Selfridge's
“New Primality Criteria and Factorizations of 2ᵐ ± 1.”
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_binary_excludes_103 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) : ¬103∣a := by
  rintro ⟨k, hk⟩
  have parity := Nat.odd_iff.mp odd
  rw [hk, Nat.mul_mod] at parity
  have residue : a%206=103 := by omega
  have witness : 415141630193∣1+(2:ℕ)^103 := by decide +kernel
  have lifted := witness.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=103) residue)
  obtain ⟨p, pp, divides, p3⟩ := exists_prime_mod3 415141630193 (by decide)
  have p2 : p≠2 := fun eq => (by decide : ¬2∣415141630193) (eq ▸ divides)
  have p5 : p∉({5} : Finset ℕ) :=
    fun h => (by decide : ¬5∣415141630193) (Finset.mem_singleton.mp h ▸ divides)
  obtain ⟨_, seed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  exact no2mod3 p (seed p pp p2 p5 (by simpa only [Nat.add_comm 1 (2^a)] using divides.trans lifted)) p3

/-- An odd prime dividing the order of a seed base also divides any exponent giving minus one. -/
private theorem no_seed_of_odd_prime_in_order {p b t d m : ℕ} (dp : d.Prime) (d2 : d≠2)
    (exponent : ¬d∣t) (period : (b:ZMod p)^(d*m)=1) (short : (b:ZMod p)^m≠1) : ¬p∣b^t+1 := by
  intro divides
  have zero := (ZMod.natCast_eq_zero_iff (b^t+1) p).mpr divides
  push_cast at zero
  have neg : (b:ZMod p)^t= -1 := by linear_combination zero
  have doubled : (b:ZMod p)^(2*t)=1 := by
    rw [Nat.mul_comm, pow_mul, neg]
    norm_num
  have order := orderOf_dvd_iff_pow_eq_one.mpr doubled
  have coprime : Nat.Coprime d (orderOf (b:ZMod p)) := by
    apply (Nat.coprime_or_dvd_of_prime dp _).resolve_right
    intro factor
    rcases dp.dvd_mul.mp (factor.trans order) with two | exp
    · exact d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp two)
    · exact exponent exp
  exact short (orderOf_dvd_iff_pow_eq_one.mp
    (coprime.symm.dvd_of_dvd_mul_left (orderOf_dvd_iff_pow_eq_one.mpr period)))

theorem five_odd_binary_seed_excludes_268380183139 {a : ℕ} (no103 : ¬103∣a) :
    ¬268380183139∣2^a+1 := by
  exact no_seed_of_odd_prime_in_order (b:=2) (m:=868544282)
    (by decide) (by decide) no103 (by reduce_mod_char) (by
      reduce_mod_char
      decide)

end Erdos1052.ForcedCore
