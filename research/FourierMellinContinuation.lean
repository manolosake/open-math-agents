-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Tactic

/-!
# Mellin continuation from the Fourier Fricke identity

A linearly bounded Fourier coefficient sequence gives a convergent kernel
on the positive real axis. A weight-two Fricke identity with positive sign
then supplies a strong functional equation. On the half-plane of absolute
convergence, removing the Gamma and conductor factors yields exactly the
original Dirichlet series. This construction uses the Fourier coefficients
directly and can be applied to the rational elliptic Euler product.

Related case: https://github.com/lefttosolve2/open-math-agents/pull/141779
-/

open Asymptotics Complex Filter MeasureTheory Set

namespace LeftToSolve.BSD

/-- Fourier series with a scaled exponential argument. -/
noncomputable def frickeFourierSeries (a : ℕ → ℂ) (α : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, a n * Complex.exp (-(α : ℂ) * (n : ℂ) * w)

private theorem re_fourierExponent (α : ℝ) (n : ℕ) (w : ℂ) :
    (-(α : ℂ) * (n : ℂ) * w).re = -α * (n : ℝ) * w.re := by
  simp [Complex.mul_re, Complex.mul_im]

/-- On each smaller right half-plane the coefficient bound gives a summable,
uniform geometric majorant. -/
theorem analyticOnNhd_frickeFourierSeries {a : ℕ → ℂ} {α : ℝ}
    (hα : 0 < α) (ha : ∀ n : ℕ, ‖a n‖ ≤ 2 * n) :
    AnalyticOnNhd ℂ (frickeFourierSeries a α) {w : ℂ | 0 < w.re} := by
  intro w hw
  have hw' : 0 < w.re := hw
  let U := {z : ℂ | w.re / 2 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hwU : w ∈ U := by dsimp [U]; linarith
  let r := Real.exp (-α * (w.re / 2))
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (by positivity)
  have majorant := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.mul_left (2 : ℝ)
  refine DifferentiableOn.analyticAt (s := U) ?_ (hU.mem_nhds hwU)
  refine Complex.differentiableOn_tsum_of_summable_norm majorant
    (fun n ↦ Differentiable.differentiableOn (by fun_prop)) hU (fun n z hz ↦ ?_)
  have hzr : w.re / 2 < z.re := hz
  have he : Real.exp (-α * z.re) ≤ r := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hzr.le (neg_nonpos.mpr hα.le)
  rw [norm_mul, Complex.norm_exp, re_fourierExponent α n,
    show -α * (n : ℝ) * z.re = (n : ℝ) * (-α * z.re) by ring, Real.exp_nat_mul, ← mul_assoc]
  exact mul_le_mul (ha n) (pow_le_pow_left₀ (Real.exp_pos _).le he n) (by positivity) (by positivity)

/-- The Fourier expansion on the positive imaginary axis at scale `α`. -/
noncomputable def positiveFourierSeries (a : ℕ → ℂ) (α t : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (Real.exp (-(α * t)) : ℂ) ^ n

/-- On the half-line used by the Fricke split, the Fourier coefficients
give an explicit exponential majorant. -/
theorem norm_positiveFourierSeries_le {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 2 * n)
    {α t : ℝ} (hα : 1 / 78 ≤ α) (ht : 1 ≤ t) :
    ‖positiveFourierSeries a α t‖ ≤ 2 * 79 ^ 2 * Real.exp (-((1 / 78) * t)) := by
  let q := Real.exp (-(α * t))
  let Q := Real.exp (-((1 / 78 : ℝ) * t))
  have qpos : 0 < q := Real.exp_pos _
  have Qpos : 0 < Q := Real.exp_pos _
  have qQ : q ≤ Q := Real.exp_le_exp.mpr <|
    neg_le_neg (mul_le_mul_of_nonneg_right hα (zero_le_one.trans ht))
  have Qsmall : Q ≤ 78 / 79 := by
    calc
      Q ≤ Real.exp (-(1 / 78 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ _ := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (1 / 78 : ℝ)]
  have qnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos qpos]
    exact (qQ.trans Qsmall).trans_lt (by norm_num)
  have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one qnorm).mul_left (2 : ℝ)
  have hterm (n : ℕ) : ‖a n * (q : ℂ) ^ n‖ ≤ 2 * ((n : ℝ) * q ^ n) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos qpos, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha n) (pow_nonneg qpos.le _)
  have hden : (1 / 79 : ℝ) ≤ 1 - q := by linarith [qQ.trans Qsmall]
  have hineq : q / (1 - q) ^ 2 ≤ Q / (1 / 79 : ℝ) ^ 2 :=
    div_le_div₀ Qpos.le qQ (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 2)
  calc
    ‖positiveFourierSeries a α t‖ ≤ 2 * (q / (1 - q) ^ 2) :=
      tsum_of_norm_bounded hsum hterm
    _ ≤ 2 * (Q / (1 / 79 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hineq (by norm_num)
    _ = _ := by dsimp [Q]; ring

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
#print axioms LeftToSolve.BSD.fourierWeightTwoPair_isStrong
#print axioms LeftToSolve.BSD.uncompletedFourierMellin_eq_LSeries
