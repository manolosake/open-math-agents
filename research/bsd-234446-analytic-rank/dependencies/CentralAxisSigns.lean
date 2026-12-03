-- SPDX-License-Identifier: Apache-2.0
import AnalyticAxisSigns
import EvenCentralTaylor
import MellinCauchyBound

/-!
# A sign criterion for the central second derivative

For an even completion with real coefficients and a positive quartic term,
the quadratic term vanishes exactly when the real parts on both axes are
nonnegative in a neighborhood of the center. The sign test needs no estimate
for the quadratic term.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace LeftToSolve.BSD

noncomputable section

private theorem strongEvenCompletion_reflect {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f) (s : ℂ) :
    P.Λ (2 - s) = P.Λ s := by
  simpa [hk, hsign, hP.symm_Λ_eq, hself, ← hP.Λ_eq] using P.functional_equation s

theorem strongEvenCompletion_odd_derivative {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (n : ℕ) (hn : (-1 : ℂ) ^ n = -1) : iteratedDeriv n P.Λ 1 = 0 := by
  have h := congrArg (fun G : ℂ → ℂ ↦ iteratedDeriv n G 1)
    (funext (strongEvenCompletion_reflect hP hk hsign hself))
  simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, hn,
    show (2 - 1 : ℂ) = 1 by norm_num] at h
  linear_combination (-1 / 2 : ℂ) * h

theorem strongEvenCompletion_second_eq_factor_mul {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    {L C : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hL0 : L 1 = 0)
    (hC : AnalyticAt ℂ C 1) (hC0 : C 1 ≠ 0) (hComp : P.Λ =ᶠ[𝓝 (1 : ℂ)] C * L) :
    iteratedDeriv 2 P.Λ 1 = C 1 * iteratedDeriv 2 L 1 := by
  have hL1 : iteratedDeriv 1 L 1 = 0 := by
    have h := (hComp.iteratedDeriv_eq 1).symm.trans
      (strongEvenCompletion_odd_derivative hP hk hsign hself 1 (by norm_num))
    rw [iteratedDeriv_mul hC.contDiffAt hL.contDiffAt] at h
    simpa [Finset.sum_range_succ, hL0, hC0] using h
  rw [hComp.iteratedDeriv_eq 2, iteratedDeriv_mul hC.contDiffAt hL.contDiffAt]
  simp [Finset.sum_range_succ, hL0, hL1]

/-- A real weight-two Mellin completion inherits the two-axis criterion.
Multiplication by a nonzero analytic completion factor preserves the vanishing
of the ordinary second derivative when the central value is zero. -/
theorem strongEvenCompletion_twoAxes_nonneg_iff_second_eq_zero {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (hReal : ∀ t > 0, (P.f t).im = 0) (hFourth : 0 < (iteratedDeriv 4 P.Λ 1).re)
    {L C : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hL0 : L 1 = 0)
    (hC : AnalyticAt ℂ C 1) (hC0 : C 1 ≠ 0) (hComp : P.Λ =ᶠ[𝓝 (1 : ℂ)] C * L) :
    (∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
      0 ≤ (P.Λ (1 + (t : ℂ))).re ∧ 0 ≤ (P.Λ (1 + (t : ℂ) * Complex.I)).re) ↔
    iteratedDeriv 2 L 1 = 0 := by
  let F : ℂ → ℂ := fun z ↦ P.Λ (1 + z)
  have hShift : Differentiable ℂ (fun z : ℂ ↦ 1 + z) := by fun_prop
  have hF : Differentiable ℂ F := hP.differentiable_Λ.comp hShift
  have hZero : F 0 = 0 := by simpa [F, hL0] using hComp.self_of_nhds
  have hOdd (n : ℕ) (hn : (-1 : ℂ) ^ n = -1) : iteratedDeriv n F 0 = 0 := by
    simpa [F, iteratedDeriv_comp_const_add] using strongEvenCompletion_odd_derivative hP hk hsign hself n hn
  have hSecondReal : (iteratedDeriv 2 F 0).im = 0 := by
    have h := congrArg Complex.im (centralTaylorCoeff_ofReal_re hF (strongCompletion_real hP hReal) 2)
    simp [centralTaylorCoeff, Nat.factorial] at h
    linarith
  have hSecond := strongEvenCompletion_second_eq_factor_mul hP hk hsign hself hL hL0 hC hC0 hComp
  have hFourthF : 0 < (iteratedDeriv 4 F 0).re := by
    simpa [F, iteratedDeriv_comp_const_add] using hFourth
  have h := analyticAt_twoAxes_nonneg_iff (hF.analyticAt 0) hZero
    (hOdd 1 (by norm_num)) (hOdd 3 (by norm_num)) hSecondReal hFourthF
  simpa [F, iteratedDeriv_comp_const_add, hSecond, hC0] using h

private theorem real_cpow_log {u : ℝ} (hu : 0 < u) (z : ℂ) :
    (u : ℂ) ^ z = Complex.exp ((Real.log u : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    ← Complex.ofReal_log hu.le]

private theorem re_strongEvenMellin {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (hReal : ∀ u > 0, (P.f u).im = 0) (z : ℂ) (K : ℝ → ℝ)
    (hKernel : ∀ (u : ℝ), 1 < u → ((u : ℂ) ^ z + (u : ℂ) ^ (-z)).re = 2 * K u) :
    (P.Λ (1 + z)).re = 2 * ∫ u in Ioi (1 : ℝ), K u * (P.f u).re := by
  have hIntegrable (s : ℂ) : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ s * P.f u) (Ioi 1) := by
    have h := (hP.hasMellin (1 + s)).1
    simp only [MellinConvergent, add_sub_cancel_left, smul_eq_mul] at h
    exact h.mono_set (Ioi_subset_Ioi zero_le_one)
  have hSum : IntegrableOn (fun u : ℝ ↦ ((u : ℂ) ^ z + (u : ℂ) ^ (-z)) * P.f u) (Ioi 1) := by
    simp only [add_mul]
    exact (hIntegrable z).add (hIntegrable (-z))
  rw [strongEvenMellin_split hP hk hsign hself z, ← RCLike.re_eq_complex_re, ← integral_re hSum,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := zero_lt_one.trans hu
  rw [RCLike.re_eq_complex_re, Complex.mul_re, hReal u hu0, mul_zero, sub_zero, hKernel u hu]
  ring

/-- In the half-line Mellin model, the exact zero is equivalent to two
weighted real integrals being nonnegative for every sufficiently small shift. -/
theorem strongEvenCompletion_twoMellinSigns_iff_second_eq_zero {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (hReal : ∀ t > 0, (P.f t).im = 0) (hFourth : 0 < (iteratedDeriv 4 P.Λ 1).re)
    {L C : ℂ → ℂ} (hL : AnalyticAt ℂ L 1) (hL0 : L 1 = 0)
    (hC : AnalyticAt ℂ C 1) (hC0 : C 1 ≠ 0) (hComp : P.Λ =ᶠ[𝓝 (1 : ℂ)] C * L) :
    (∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ,
      0 ≤ (∫ u in Ioi (1 : ℝ), Real.cosh (x * Real.log u) * (P.f u).re) ∧
      0 ≤ (∫ u in Ioi (1 : ℝ), Real.cos (x * Real.log u) * (P.f u).re)) ↔
    iteratedDeriv 2 L 1 = 0 := by
  have hCosh (x : ℝ) : (P.Λ (1 + (x : ℂ))).re =
      2 * ∫ u in Ioi (1 : ℝ), Real.cosh (x * Real.log u) * (P.f u).re := by
    refine re_strongEvenMellin hP hk hsign hself hReal (x : ℂ) _ fun u hu ↦ ?_
    have h := real_cpow_log (zero_lt_one.trans hu : 0 < u)
    rw [h, h, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, Real.cosh_eq]
    ring_nf
  have hCos (x : ℝ) : (P.Λ (1 + (x : ℂ) * Complex.I)).re =
      2 * ∫ u in Ioi (1 : ℝ), Real.cos (x * Real.log u) * (P.f u).re := by
    refine re_strongEvenMellin hP hk hsign hself hReal ((x : ℂ) * Complex.I) _ fun u hu ↦ ?_
    have h := real_cpow_log (zero_lt_one.trans hu : 0 < u)
    have hPos : (Real.log u : ℂ) * ((x : ℂ) * Complex.I) =
        ((x * Real.log u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hNeg : (Real.log u : ℂ) * (-((x : ℂ) * Complex.I)) =
        ((-(x * Real.log u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, h, hPos, hNeg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Real.cos_neg, mul_zero, zero_mul, sub_zero]
    ring
  have h := strongEvenCompletion_twoAxes_nonneg_iff_second_eq_zero hP hk hsign hself
    hReal hFourth hL hL0 hC hC0 hComp
  simpa only [hCosh, hCos, mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)] using h

end

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.strongEvenCompletion_twoAxes_nonneg_iff_second_eq_zero
#print axioms LeftToSolve.BSD.strongEvenCompletion_twoMellinSigns_iff_second_eq_zero
