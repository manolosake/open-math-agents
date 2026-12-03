-- SPDX-License-Identifier: Apache-2.0
import Mathlib.NumberTheory.ArithmeticFunction.LFunction
import Mathlib.Tactic

/-!
# Prime-power coefficients of an Euler product

When the bases are distinct rational primes and the constant coefficients
are one, a coefficient at a prime power comes from its single local factor.
-/

open ArithmeticFunction Filter

namespace LeftToSolve.BSD

variable {ι A : Type*} [CommSemiring A]

private theorem mul_localFactor_apply_of_ne
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i j : ι) (hij : j ≠ i) (g : ArithmeticFunction A) (k : ℕ) :
    (g * ofPowerSeries (q j) (F j)) (q i ^ k) = g (q i ^ k) := by
  classical
  have hPos : q i ^ k ≠ 0 := pow_ne_zero _ (hq i).ne_zero
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single (q i ^ k, 1)]
  · simp [hConst]
  · intro ab hab hne
    have hp := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have hOne : ab.2 ≠ 1 := by
      intro h
      exact hne (Prod.ext (by simpa only [h, mul_one] using hp) h)
    have hPow : ¬ ∃ s, q j ^ s = ab.2 := by
      rintro ⟨s, hs⟩
      have hs₀ : s ≠ 0 := by
        rintro rfl
        exact hOne (by simpa only [pow_zero] using hs.symm)
      have hd : q j ∣ q i ^ k := by
        refine (dvd_pow_self (q j) hs₀).trans (hs ▸ ?_)
        exact ⟨ab.1, hp.symm.trans (Nat.mul_comm _ _)⟩
      exact hij (hInjective ((Nat.prime_dvd_prime_iff_eq (hq j) (hq i)).mp
        ((hq j).prime.dvd_of_dvd_pow hd)))
    rw [ofPowerSeries_apply (hq j).one_lt, Function.extend_apply', Pi.zero_apply, mul_zero]
    exact hPow
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hPos⟩)).elim

private theorem partialEulerProduct_apply_pow
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) (s : Finset ι) (hi : i ∈ s) :
    (∏ j ∈ s, ofPowerSeries (q j) (F j)) (q i ^ k) = (F i).coeff k := by
  classical
  have hRest (t : Finset ι) (ht : i ∉ t) (g : ArithmeticFunction A) :
      (g * ∏ j ∈ t, ofPowerSeries (q j) (F j)) (q i ^ k) = g (q i ^ k) := by
    induction t using Finset.induction_on generalizing g with
    | empty => simp
    | insert j t hj ih =>
      have hji : j ≠ i := by
        intro h
        exact ht (Finset.mem_insert.mpr (Or.inl h.symm))
      have ht₀ : i ∉ t := fun h ↦ ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hj, ← mul_assoc, ih ht₀]
      exact mul_localFactor_apply_of_ne q hq hInjective F hConst i j hji g k
  rw [← Finset.mul_prod_erase s _ hi, hRest _ (Finset.notMem_erase i s),
    ofPowerSeries_apply_pow (hq i).one_lt]

theorem eulerProduct_ofPowerSeries_apply_pow
    (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hInjective : Function.Injective q)
    (F : ι → PowerSeries A) (hConst : ∀ i, (F i).constantCoeff = 1)
    (i : ι) (k : ℕ) :
    eulerProduct (fun i ↦ ofPowerSeries (q i) (F i)) (q i ^ k) = (F i).coeff k := by
  classical
  let : Northcott q := ⟨fun b ↦ (Set.finite_Iic b).preimage hInjective.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries q F hConst (q i ^ k)
  have hContains : ∀ᶠ s : Finset ι in atTop, i ∈ s := by
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    exact hs (Finset.mem_singleton_self i)
  obtain ⟨s, hLimit, hi⟩ := (h.and hContains).exists
  exact hLimit.symm.trans (partialEulerProduct_apply_pow q hq hInjective F hConst i k s hi)

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.eulerProduct_ofPowerSeries_apply_pow
