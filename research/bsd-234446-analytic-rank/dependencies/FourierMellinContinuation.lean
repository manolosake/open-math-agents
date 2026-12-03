-- SPDX-License-Identifier: Apache-2.0
import FrickeMellinReflection
import MellinCauchyBound
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Mellin continuation from a real Fourier identity

The Fourier coefficients give the local integrability and rapid decay of
the kernel. A real weight-two Fricke identity supplies the function
equation. The Mellin transform then agrees with the completed Dirichlet
series on its half-plane of absolute convergence.
-/

open Asymptotics Complex Filter MeasureTheory Set

namespace LeftToSolve.BSD

private theorem positiveFourierSeries_eq_frickeFourierSeries (a : ℕ → ℂ) (α t : ℝ) :
    positiveFourierSeries a α t = frickeFourierSeries a α (t : ℂ) := by
  unfold positiveFourierSeries frickeFourierSeries
  congr 1
  funext n
  rw [show -(α : ℂ) * (n : ℂ) * (t : ℂ) = ↑((n : ℝ) * (-(α * t))) by
    push_cast
    ring, ← Complex.ofReal_exp, Real.exp_nat_mul, Complex.ofReal_pow]

private theorem positiveFourierSeries_hasSum {a : ℕ → ℂ} {α t : ℝ}
    (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) (hα : 0 < α) (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ a n * (Real.exp (-(α * (n : ℝ)) * t) : ℂ))
      (positiveFourierSeries a α t) := by
  let q := Real.exp (-(α * t))
  have hq₀ : 0 < q := Real.exp_pos _
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq₀, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr (mul_pos hα ht)
  have hSum : Summable (fun n : ℕ ↦ a n * (q : ℂ) ^ n) := by
    apply Summable.of_norm_bounded
      ((hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.mul_left (2 : ℝ))
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq₀, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg hq₀.le n)
  have hEq (n : ℕ) : Real.exp (-(α * (n : ℝ)) * t) = q ^ n := by
    rw [show -(α * (n : ℝ)) * t = (n : ℝ) * (-(α * t)) by ring, Real.exp_nat_mul]
  simpa only [hEq, Complex.ofReal_pow, positiveFourierSeries, q] using hSum.hasSum

/-- The Mellin transform of the Fourier series has the ordinary Dirichlet
series as its remaining factor after removing `Γ(s) α⁻ˢ`. -/
theorem positiveFourierSeries_mellin {a : ℕ → ℂ} {α : ℝ} {s : ℂ}
    (ha₀ : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) (hα : 0 < α)
    (hs : 0 < s.re) (hSum : LSeriesSummable a s) :
    mellin (positiveFourierSeries a α) s = (Complex.Gamma s / (α : ℂ) ^ s) * LSeries a s := by
  have hNorm : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ s.re) := by
    have hEq (n : ℕ) : ‖LSeries.term a s n‖ = ‖a n‖ / (n : ℝ) ^ s.re := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ha₀]
      · rw [LSeries.norm_term_eq, if_neg hn]
    simpa only [hEq] using hSum.norm
  have hScaled : Summable (fun n : ℕ ↦ ‖a n‖ / (α * (n : ℝ)) ^ s.re) := by
    simpa only [Real.mul_rpow hα.le (Nat.cast_nonneg _), ← div_div, mul_comm (α ^ s.re)] using
      hNorm.div_const (α ^ s.re)
  have hPositive (n : ℕ) : a n = 0 ∨ 0 < α * (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl ha₀
    · exact Or.inr (mul_pos hα (Nat.cast_pos.mpr hn))
  have hM := hasSum_mellin (p := fun n : ℕ ↦ α * (n : ℝ)) hPositive hs
    (fun _ ht ↦ positiveFourierSeries_hasSum ha hα ht) hScaled
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hTerm (n : ℕ) :
      Complex.Gamma s * a n / (↑(α * (n : ℝ)) : ℂ) ^ s =
        (Complex.Gamma s / (α : ℂ) ^ s) * LSeries.term a s n := by
    rw [LSeries.term_of_ne_zero' hs₀, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hα.le (Nat.cast_nonneg _),
      Complex.ofReal_natCast, div_mul_div_comm]
  simp_rw [hTerm] at hM
  exact hM.unique (hSum.hasSum.mul_left _)

/-- The real Fricke relation makes the Fourier kernel a self-dual strong
pair of weight two and positive sign. -/
noncomputable def fourierWeightTwoPair (a : ℕ → ℂ) (α : ℝ)
    (hα : 1 / 78 ≤ α) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    (hFricke : ∀ t : ℝ, 0 < t →
      positiveFourierSeries a α (1 / t) = (t : ℂ) ^ 2 * positiveFourierSeries a α t) :
    WeakFEPair ℂ := by
  let f := positiveFourierSeries a α
  have hαpos : 0 < α := lt_of_lt_of_le (by norm_num) hα
  have hContinuous : ContinuousOn f (Ioi 0) := by
    intro t ht
    have hAnalytic := (analyticOnNhd_frickeFourierSeries hαpos ha) (t : ℂ)
      (by simpa using (show 0 < t from ht) : (t : ℂ) ∈ {w : ℂ | 0 < w.re})
    have h := hAnalytic.continuousAt.comp Complex.continuous_ofReal.continuousAt
    simpa only [Function.comp_def, f, ← positiveFourierSeries_eq_frickeFourierSeries] using
      h.continuousWithinAt
  have hInt : LocallyIntegrableOn f (Ioi 0) :=
    hContinuous.locallyIntegrableOn measurableSet_Ioi
  have hTop (r : ℝ) : f =O[atTop] (fun t : ℝ ↦ t ^ r) := by
    refine (IsBigO.of_bound (2 * 79 ^ 2) ?_).trans
      (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : 0 < (1 / 78 : ℝ)) r).isBigO
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le, f, neg_mul] using
      norm_positiveFourierSeries_le ha hα ht
  exact
    { f := f
      g := f
      k := 2
      ε := 1
      f₀ := 0
      g₀ := 0
      hf_int := hInt
      hg_int := hInt
      hk := two_pos
      hε := one_ne_zero
      h_feq := fun t ht ↦ by simpa [f, Real.rpow_natCast, smul_eq_mul] using hFricke t ht
      hf_top := fun r ↦ by simpa only [sub_zero] using hTop r
      hg_top := fun r ↦ by simpa only [sub_zero] using hTop r }

theorem fourierWeightTwoPair_isStrong (a : ℕ → ℂ) (α : ℝ)
    (hα : 1 / 78 ≤ α) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n)
    (hFricke : ∀ t : ℝ, 0 < t →
      positiveFourierSeries a α (1 / t) = (t : ℂ) ^ 2 * positiveFourierSeries a α t) :
    IsStrongFEPair (fourierWeightTwoPair a α hα ha hFricke) := ⟨rfl, rfl⟩

/-- Remove the Gamma and conductor factors from the completed Mellin series. -/
noncomputable def uncompletedFourierMellin (α : ℝ) (P : WeakFEPair ℂ) (s : ℂ) : ℂ :=
  (α : ℂ) ^ s * (Complex.Gamma s)⁻¹ * P.Λ s

theorem uncompletedFourierMellin_analyticAt {α : ℝ} (hα : 0 < α)
    {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (z : ℂ) :
    AnalyticAt ℂ (uncompletedFourierMellin α P) z := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hPow := differentiable_id.const_cpow (Or.inl hαc)
  exact ((hPow.mul Complex.differentiable_one_div_Gamma).mul hP.differentiable_Λ).analyticAt z

theorem uncompletedFourierMellin_eq_LSeries {a : ℕ → ℂ} {α : ℝ} {P : WeakFEPair ℂ}
    (ha₀ : a 0 = 0) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) (hα : 0 < α)
    (hP : IsStrongFEPair P) (hKernel : P.f = positiveFourierSeries a α)
    {s : ℂ} (hs : 0 < s.re) (hSum : LSeriesSummable a s) :
    uncompletedFourierMellin α P s = LSeries a s := by
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpow := Complex.cpow_ne_zero_iff.mpr (Or.inl hαc : (α : ℂ) ≠ 0 ∨ s = 0)
  have hGamma := Complex.Gamma_ne_zero_of_re_pos hs
  unfold uncompletedFourierMellin
  rw [hP.Λ_eq, hKernel, positiveFourierSeries_mellin ha₀ ha hα hs hSum]
  field_simp

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.positiveFourierSeries_mellin
#print axioms LeftToSolve.BSD.uncompletedFourierMellin_eq_LSeries
