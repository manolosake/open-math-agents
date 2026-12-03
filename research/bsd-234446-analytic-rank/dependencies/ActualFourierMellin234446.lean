-- SPDX-License-Identifier: Apache-2.0
import ConvergenceAccepted
import FormalConjectures.Wikipedia.HasseWeil
import FourierMellinContinuation
import GlobalCoefficientBound234446
import Mathlib.Analysis.Real.Pi.Bounds
import MellinSecondDerivative

/-!
# The central Mellin kernel of 234446.a1

The coefficients are those of the formal rational Euler product. Given
the real Fricke identity, the Fourier series determines an analytic
continuation of the elliptic L-series. At a central zero its second
derivative is the normalized log-square Mellin moment of that series.
-/

open Complex Filter MeasureTheory Set
open scoped Topology

namespace LeftToSolve.BSD

noncomputable def fourierMellinScale234446 : ℝ := 2 * Real.pi / Real.sqrt 234446

noncomputable def fourierMellinCoefficient234446 (n : ℕ) : ℂ :=
  (model234446Rat.LFunction n : ℂ)

theorem fourierMellinScale234446_ge : 1 / 78 ≤ fourierMellinScale234446 := by
  have hsqrt : Real.sqrt (234446 : ℝ) ≤ 485 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold fourierMellinScale234446
  refine (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 ?_
  linarith [Real.pi_gt_d2]

theorem fourierMellinScale234446_pos : 0 < fourierMellinScale234446 :=
  lt_of_lt_of_le (by norm_num) fourierMellinScale234446_ge

theorem fourierMellinCoefficient234446_bound (n : ℕ) :
    ‖fourierMellinCoefficient234446 n‖ ≤ 2 * n := by
  rw [fourierMellinCoefficient234446, Complex.norm_intCast]
  have h : |(model234446Rat.LFunction n : ℝ)| ≤ (n : ℝ) := by
    exact_mod_cast model234446_LFunction_abs_le_index n
  exact h.trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

def FourierFricke234446 : Prop :=
  let a := fourierMellinCoefficient234446
  let α := fourierMellinScale234446
  ∀ t : ℝ, 0 < t → positiveFourierSeries a α (1 / t) = (t : ℂ) ^ 2 * positiveFourierSeries a α t

noncomputable def fourierPair234446 (h : FourierFricke234446) : WeakFEPair ℂ :=
  fourierWeightTwoPair fourierMellinCoefficient234446 fourierMellinScale234446
    fourierMellinScale234446_ge fourierMellinCoefficient234446_bound h

theorem fourierPair234446_isStrong (h : FourierFricke234446) :
    IsStrongFEPair (fourierPair234446 h) :=
  fourierWeightTwoPair_isStrong _ _ _ _ h

noncomputable def fourierContinuation234446 (h : FourierFricke234446) : ℂ → ℂ :=
  uncompletedFourierMellin fourierMellinScale234446 (fourierPair234446 h)

theorem fourierContinuation234446_hasAnalyticContinuation (h : FourierFricke234446) :
    HasseWeil.HasAnalyticContinuation model234446Rat (fourierContinuation234446 h) := by
  refine ⟨uncompletedFourierMellin_analyticAt fourierMellinScale234446_pos
    (fourierPair234446_isStrong h), ?_⟩
  intro s hs
  letI : model234446Rat.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero,
      model234446Rat, WeierstrassCurve.map_Δ, model234446_discriminant]
    norm_num
  exact uncompletedFourierMellin_eq_LSeries (a := fourierMellinCoefficient234446)
    (by simp [fourierMellinCoefficient234446]) fourierMellinCoefficient234446_bound
    fourierMellinScale234446_pos (fourierPair234446_isStrong h) rfl
    (by linarith) (OMA.solution model234446Rat.toAffine s hs)

private theorem fourierPair234446_reflect (h : FourierFricke234446) (s : ℂ) :
    (fourierPair234446 h).Λ (2 - s) = (fourierPair234446 h).Λ s := by
  let P := fourierPair234446 h
  have hP : IsStrongFEPair P := fourierPair234446_isStrong h
  have hk : P.k = 2 := rfl
  have hε : P.ε = 1 := rfl
  have hg : P.g = P.f := rfl
  have heq := P.functional_equation s
  rw [hk, hε, one_smul, hP.symm_Λ_eq, hg, ← hP.Λ_eq] at heq
  simpa using heq

/-- The Gamma factor and the conductor scale recover the completion near one. -/
theorem fourierPair234446_completed_near_one (h : FourierFricke234446) :
    (fourierPair234446 h).Λ =ᶠ[𝓝 (1 : ℂ)]
      (fun s : ℂ ↦ (fourierMellinScale234446 : ℂ) ^ (-s) *
        Complex.Gamma s * fourierContinuation234446 h s) := by
  let α := fourierMellinScale234446
  filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds (by simp : (1 : ℂ) ∈ {s : ℂ | 0 < s.re})]
    with s hs
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (show 0 < s.re from hs)
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fourierMellinScale234446_pos.ne'
  have hPow := Complex.cpow_ne_zero_iff.mpr (Or.inl hαc : (α : ℂ) ≠ 0 ∨ s = 0)
  change (fourierPair234446 h).Λ s =
    (α : ℂ) ^ (-s) * Complex.Gamma s * fourierContinuation234446 h s
  rw [Complex.cpow_neg]
  unfold fourierContinuation234446 uncompletedFourierMellin
  field_simp
  rfl

/-- At a central zero, the ordinary second derivative is the normalized
full-line log-square moment with the actual elliptic Fourier coefficients. -/
theorem fourierContinuation234446_secondDerivative (h : FourierFricke234446)
    (hCenter : fourierContinuation234446 h 1 = 0) :
    iteratedDeriv 2 (fourierContinuation234446 h) 1 =
      (fourierMellinScale234446 : ℂ) * ∫ x : ℝ,
        (x : ℂ) ^ 2 * (Real.exp x : ℂ) *
          positiveFourierSeries fourierMellinCoefficient234446 fourierMellinScale234446 (Real.exp x) := by
  let P := fourierPair234446 h
  have hP : IsStrongFEPair P := fourierPair234446_isStrong h
  exact ordinarySecondDerivative_eq_logarithmicMellinMoment (f := P.f)
    fourierMellinScale234446_pos
    P.hf_int (a := 2) (b := 0) (hP.hf_top (-2)) (by simpa only [neg_zero] using hP.hf_zero 0)
    (by norm_num) (by norm_num)
    ((fourierContinuation234446_hasAnalyticContinuation h).1 1) hCenter
    (hP.Λ_eq ▸ fourierPair234446_completed_near_one h)
    (fun s ↦ by rw [← hP.Λ_eq]; exact fourierPair234446_reflect h s)

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.fourierContinuation234446_hasAnalyticContinuation
#print axioms LeftToSolve.BSD.fourierContinuation234446_secondDerivative
