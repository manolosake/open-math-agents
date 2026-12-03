-- SPDX-License-Identifier: Apache-2.0
import ActualFourierMellin234446
import QuarticCertificate234446
import WeakBSDMellinSigns

/-!
# The quartic certificate for the actual Fourier coefficients

The directed-rounding moment certificate uses the same integer table as
the formal Euler product. The geometric majorant follows from the bound
on the actual coefficients. Together they discharge the coefficient
inputs in the analytic rank-four test for 234446.a1.

Quartic certificate and directed Horner bounds from
https://github.com/lefttosolve2/open-math-agents/pull/140030.
-/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace LeftToSolve.BSD

private theorem model234446_real_coefficient_bound (n : ℕ) :
    |(model234446Rat.LFunction n : ℝ)| ≤ 2 * n := by
  have h : |(model234446Rat.LFunction n : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast model234446_LFunction_abs_le_index n
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

set_option maxRecDepth 100000 in
private theorem stored_eq_certified_prefix (n : ℕ) :
    FourierPrefix234446.stored[n]?.getD 0 = a234446Prefix n := rfl

private theorem model234446_matches_certified_prefix (n : ℕ) (hn : n < 901) :
    model234446Rat.LFunction n = a234446Prefix n :=
  (model234446_LFunction_prefix n hn).trans (stored_eq_certified_prefix n)

theorem fourierPair234446_eq_normalized (h : FourierFricke234446) {t : ℝ} (ht : 0 < t) :
    (fourierPair234446 h).f t =
      ((qConductor 234446 t * normalizedFourier model234446Rat.LFunction
        (qConductor 234446 t) : ℝ) : ℂ) := by
  let q : ℝ := qConductor 234446 t
  have qpos : 0 < q := Real.exp_pos _
  have hScale : 0 < 2 * Real.pi / Real.sqrt (234446 : ℝ) := by positivity
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg qpos.le]
    change Real.exp (-(2 * Real.pi / Real.sqrt (234446 : ℝ)) * t) < 1
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hScale) ht
  have hSum : Summable (fun n : ℕ ↦ (model234446Rat.LFunction n : ℝ) * q ^ n) := by
    apply Summable.of_norm_bounded
      ((hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.mul_left (2 : ℝ))
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg qpos.le n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (model234446_real_coefficient_bound n)
      (pow_nonneg qpos.le n)
  have hReal : (fourierPair234446 h).f t =
      ((∑' n : ℕ, (model234446Rat.LFunction n : ℝ) * q ^ n : ℝ) : ℂ) := by
    change positiveFourierSeries fourierMellinCoefficient234446 fourierMellinScale234446 t = _
    simp only [positiveFourierSeries, fourierMellinCoefficient234446,
      Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
      q, qConductor, fourierMellinScale234446, neg_mul, Nat.cast_ofNat]
  rw [hReal, hSum.tsum_eq_zero_add]
  simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_mul, zero_add]
  congr 1
  change (∑' n : ℕ, (model234446Rat.LFunction (n + 1) : ℝ) * q ^ (n + 1)) =
    q * ∑' n : ℕ, (model234446Rat.LFunction (n + 1) : ℝ) * q ^ n
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_succ]; ring

theorem fourierPair234446_fourth_gt_1300 (h : FourierFricke234446) :
    1300 < (iteratedDeriv 4 (fourierPair234446 h).Λ 1).re :=
  completed_fourth_derivative234446_gt_1300 (P := fourierPair234446 h)
    ⟨rfl, rfl⟩ rfl rfl rfl model234446_real_coefficient_bound
    model234446_matches_certified_prefix fun t ht ↦ by
      rw [fourierPair234446_eq_normalized h (zero_lt_one.trans_le ht), Complex.ofReal_re]

noncomputable instance : model234446Rat.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero,
    model234446Rat, WeierstrassCurve.map_Δ, model234446_discriminant]
  norm_num

noncomputable def secondLogMoment234446 : ℂ :=
  ∫ x : ℝ, (x : ℂ) ^ 2 * (Real.exp x : ℂ) *
    positiveFourierSeries fourierMellinCoefficient234446 fourierMellinScale234446 (Real.exp x)

/-- For this curve the Fourier data discharge the upper analytic-rank
test. The remaining equality is the log-square moment, under the real
Fricke identity and the stated arithmetic rank inputs. -/
theorem weakBSD234446_iff_logSquareMoment (h : FourierFricke234446)
    (hRank : Module.finrank ℤ model234446Rat.toAffine.Point = 4)
    (hRankZero : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation model234446Rat L →
      meromorphicOrderAt L 1 = 0 → Module.finrank ℤ model234446Rat.toAffine.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
      secondLogMoment234446 = 0 := by
  let L := fourierContinuation234446 h
  let P := fourierPair234446 h
  let α := fourierMellinScale234446
  let C (s : ℂ) := (α : ℂ) ^ (-s) * Complex.Gamma s
  have hL : HasseWeil.HasAnalyticContinuation model234446Rat L :=
    fourierContinuation234446_hasAnalyticContinuation h
  have hCenter : L 1 = 0 := by
    by_contra hNe
    have ha := hL.1 1
    have hOrder : meromorphicOrderAt L 1 = 0 := by
      rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hNe]
      rfl
    have hZero := hRankZero L hL.hasMeromorphicContinuation hOrder
    omega
  have hα : 0 < α := by unfold α fourierMellinScale234446; positivity
  have hαc := Complex.ofReal_ne_zero.mpr hα.ne'
  have hΓ : AnalyticAt ℂ Complex.Gamma 1 := by
    refine DifferentiableOn.analyticAt (s := {s : ℂ | 0 < s.re}) ?_
      ((Complex.isOpen_re_gt 0).mem_nhds (by simp))
    intro s hs
    refine (Complex.differentiableAt_Gamma s fun n hn ↦ ?_).differentiableWithinAt
    have hpos : 0 < s.re := hs
    rw [hn, Complex.neg_re, Complex.natCast_re] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : AnalyticAt ℂ C 1 :=
    (((differentiable_id.neg).const_cpow (Or.inl hαc)).analyticAt _).mul hΓ
  have hC0 : C 1 ≠ 0 := by simp [C, Complex.cpow_neg, hαc]
  have hComp : P.Λ =ᶠ[𝓝 (1 : ℂ)] C * L := fourierPair234446_completed_near_one h
  have hReal : ∀ t > 0, (P.f t).im = 0 := fun _ ht ↦ by
    exact (congrArg Complex.im (fourierPair234446_eq_normalized h ht)).trans (Complex.ofReal_im _)
  have h4 : 0 < (iteratedDeriv 4 P.Λ 1).re :=
    (by norm_num : (0 : ℝ) < 1300).trans (fourierPair234446_fourth_gt_1300 h)
  rw [weakBSD_four_iff_twoMellinSigns model234446Rat.toAffine hRank hL hCenter hC hC0
      (P := P) ⟨rfl, rfl⟩ rfl rfl rfl hComp hReal h4,
    strongEvenCompletion_twoMellinSigns_iff_second_eq_zero (P := P)
      ⟨rfl, rfl⟩ rfl rfl rfl hReal h4 (hL.1 1) hCenter hC hC0 hComp,
    show iteratedDeriv 2 L 1 = (α : ℂ) * secondLogMoment234446 from
      fourierContinuation234446_secondDerivative h hCenter]
  simp only [mul_eq_zero, hαc, false_or]

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.fourierPair234446_fourth_gt_1300
#print axioms LeftToSolve.BSD.weakBSD234446_iff_logSquareMoment
