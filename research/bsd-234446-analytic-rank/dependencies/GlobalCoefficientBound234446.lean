-- SPDX-License-Identifier: Apache-2.0
import GlobalEulerCoefficient234446
import Mathlib.Data.Nat.Factorization.Induction

/-!
# A coefficient bound for 234446.a1

The finite character sum gives the elementary prime bound `|aₚ| ≤ p`.
For the endpoint `|aₚ| = p` with `p ≥ 4`, the absolute values of
successive prime-power coefficients have ratios between `p - 2` and `p`.
Together with the strict case and multiplicativity, this supplies the
coefficient estimate needed by the Mellin tail.
-/

namespace LeftToSolve.BSD

open FourierPrefix234446

private theorem abs_primePowerCoefficient_le_of_strict {a q p : ℤ}
    (hp : 0 < p) (ha : |a| < p) (hq : |q| ≤ p) (k : ℕ) :
    |primePowerCoefficient a q k| ≤ p ^ k := by
  have ha' : |a| ≤ p - 1 := by omega
  induction k using Nat.twoStepInduction with
  | zero => simp [primePowerCoefficient]
  | one => simpa [primePowerCoefficient] using ha.le
  | more k h₀ h₁ =>
    have hp₀ : 0 ≤ p := hp.le
    calc
      |primePowerCoefficient a q (k + 2)| ≤
          |a| * |primePowerCoefficient a q (k + 1)| + |q| * |primePowerCoefficient a q k| := by
        rw [primePowerCoefficient, sub_eq_add_neg, ← abs_mul, ← abs_mul, ← abs_neg (q * _)]
        exact abs_add_le _ _
      _ ≤ (p - 1) * p ^ (k + 1) + p * p ^ k := by
        exact add_le_add
          (mul_le_mul ha' h₁ (abs_nonneg _) (by omega))
          (mul_le_mul hq h₀ (abs_nonneg _) hp₀)
      _ = p ^ (k + 2) := by rw [pow_succ p (k + 1), pow_succ p k]; ring

private theorem primePowerCoefficient_neg_trace (a q : ℤ) (k : ℕ) :
    primePowerCoefficient (-a) q k = (-1 : ℤ) ^ k * primePowerCoefficient a q k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [primePowerCoefficient]
  | one => simp [primePowerCoefficient]
  | more k h₀ h₁ =>
    simp only [primePowerCoefficient, h₀, h₁, pow_succ (-1 : ℤ) (k + 1), pow_succ (-1 : ℤ) k]
    ring

private theorem primePowerCoefficient_endpoint (p : ℤ) (hp : 4 ≤ p) (k : ℕ) :
    0 ≤ primePowerCoefficient p p k ∧
      (p - 2) * primePowerCoefficient p p k ≤ primePowerCoefficient p p (k + 1) ∧
      primePowerCoefficient p p (k + 1) ≤ p * primePowerCoefficient p p k ∧
      primePowerCoefficient p p k ≤ p ^ k := by
  induction k with
  | zero => simp [primePowerCoefficient]
  | succ k ih =>
    obtain ⟨hNonneg, hLower, hUpper, hPow⟩ := ih
    have hSuccNonneg : 0 ≤ primePowerCoefficient p p (k + 1) :=
      (mul_nonneg (by omega) hNonneg).trans hLower
    have hTwice : p * primePowerCoefficient p p k ≤ 2 * primePowerCoefficient p p (k + 1) :=
      (mul_le_mul_of_nonneg_right (show p ≤ 2 * (p - 2) by omega) hNonneg).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hLower (by decide))
    refine ⟨hSuccNonneg, ?_, ?_, ?_⟩
    · rw [primePowerCoefficient]
      linarith only [hTwice]
    · rw [primePowerCoefficient]
      exact sub_le_self _ (mul_nonneg (by omega) hNonneg)
    · rw [pow_succ, mul_comm]
      exact hUpper.trans (mul_le_mul_of_nonneg_left hPow (by omega))

private theorem abs_primePowerCoefficient_le_of_weak {a p : ℤ}
    (hp : 4 ≤ p) (ha : |a| ≤ p) (k : ℕ) :
    |primePowerCoefficient a p k| ≤ p ^ k := by
  by_cases hStrict : |a| < p
  · exact abs_primePowerCoefficient_le_of_strict (by omega) hStrict
      (by rw [abs_of_nonneg (by omega : 0 ≤ p)]) k
  have hEq : |a| = p := le_antisymm ha (le_of_not_gt hStrict)
  obtain ⟨hNonneg, _, _, hPow⟩ := primePowerCoefficient_endpoint p hp k
  by_cases ha₀ : 0 ≤ a
  · rw [abs_of_nonneg ha₀] at hEq
    simpa only [hEq, abs_of_nonneg hNonneg] using hPow
  have ha' : a = -p := by rw [abs_of_neg (lt_of_not_ge ha₀)] at hEq; omega
  rw [ha', primePowerCoefficient_neg_trace, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg hNonneg]
  exact hPow

private theorem abs_goodPrimeTrace_le (p : ℕ) [Fact p.Prime] : |goodPrimeTrace p| ≤ (p : ℤ) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [goodPrimeTrace_eq_character_sum, abs_neg]
  let χ (x : ZMod p) := quadraticChar (ZMod p) (x * (x * (4 * x - 3) - 316) + 1156)
  change |∑ x : ZMod p, χ x| ≤ (p : ℤ)
  calc
    _ ≤ ∑ x : ZMod p, |χ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ZMod p, (1 : ℤ) := Finset.sum_le_sum fun x _ ↦ by
      unfold χ
      rcases quadraticChar_isQuadratic (ZMod p) (x * (x * (4 * x - 3) - 316) + 1156)
        with h | h | h <;> rw [h] <;> norm_num
    _ = (p : ℤ) := by simp [ZMod.card]

private theorem primePowerCoefficient_at_three_shift (k : ℕ) :
    primePowerCoefficient (-3) 3 (k + 6) = -27 * primePowerCoefficient (-3) 3 k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h₀ h₁ =>
    change -3 * primePowerCoefficient (-3) 3 (k + 6 + 1) -
      3 * primePowerCoefficient (-3) 3 (k + 6) =
      -27 * (-3 * primePowerCoefficient (-3) 3 (k + 1) -
        3 * primePowerCoefficient (-3) 3 k)
    rw [show k + 6 + 1 = k + 1 + 6 by omega, h₁, h₀]
    ring

private theorem abs_primePowerCoefficient_at_three (k : ℕ) :
    |primePowerCoefficient (-3) 3 k| ≤ (3 : ℤ) ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 6
    · interval_cases k <;> decide
    let j := k - 6
    have hj : j < k := by dsimp [j]; omega
    have hEq : k = j + 6 := by dsimp [j]; omega
    calc
      _ = 27 * |primePowerCoefficient (-3) 3 j| := by
        rw [hEq, primePowerCoefficient_at_three_shift, abs_mul]
        norm_num
      _ ≤ 27 * (3 : ℤ) ^ j := mul_le_mul_of_nonneg_left (ih j hj) (by decide)
      _ ≤ (3 : ℤ) ^ j * (3 : ℤ) ^ 6 := by
        rw [mul_comm 27]
        exact mul_le_mul_of_nonneg_left (by decide) (pow_nonneg (by decide) j)
      _ = (3 : ℤ) ^ k := by rw [hEq, pow_add]

private theorem abs_primePowerForCurve_le (p : ℕ) (hp : p.Prime) (k : ℕ) :
    |primePowerForCurve p k| ≤ (p : ℤ) ^ k := by
  let : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne p 2 with rfl | hTwo
  · apply abs_primePowerCoefficient_le_of_strict (p := 2) (by decide) _ _ k <;> decide
  rcases eq_or_ne p 117223 with rfl | hBig
  · apply abs_primePowerCoefficient_le_of_strict (p := 117223) (by decide) _ _ k <;> decide
  rcases eq_or_ne p 3 with rfl | hThree
  · change |primePowerCoefficient (primeTrace 3) 3 k| ≤ (3 : ℤ) ^ k
    rw [show primeTrace 3 = -3 by decide]
    exact abs_primePowerCoefficient_at_three k
  simp only [primePowerForCurve, primeTrace, hTwo, hBig, or_self, if_false]
  exact abs_primePowerCoefficient_le_of_weak
    (by exact_mod_cast (show 4 ≤ p by have := hp.two_le; omega)) (abs_goodPrimeTrace_le p) k

/-- Each coefficient of the actual formal L-function has absolute value at most its index. -/
theorem model234446_LFunction_abs_le_index (n : ℕ) : |model234446Rat.LFunction n| ≤ (n : ℤ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [model234446_LFunction_apply_pow p hp, Nat.cast_pow]
    exact abs_primePowerForCurve_le p hp k
  | coprime m n _ _ hmn hm hn =>
    rw [model234446_LFunction_isMultiplicative.map_mul_of_coprime hmn, abs_mul, Nat.cast_mul]
    exact mul_le_mul hm hn (abs_nonneg _) (Nat.cast_nonneg m)

theorem model234446_LSeries_summable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n ↦ (model234446Rat.LFunction n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ ↦ ?_⟩
  norm_num only [Complex.norm_intCast, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  exact_mod_cast model234446_LFunction_abs_le_index n

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.model234446_LFunction_abs_le_index
#print axioms LeftToSolve.BSD.model234446_LSeries_summable
