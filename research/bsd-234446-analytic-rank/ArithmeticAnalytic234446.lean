-- SPDX-License-Identifier: Apache-2.0
import ActualQuarticMoment234446
import RankForBSD234446

/-! # Central values and weak BSD for 234446.a1

The arithmetic and Fourier calculations use two definitions of the same
rational Weierstrass model. Combining them gives a criterion with the real
Fricke identity as its only assumption. A central zero can be supplied
directly in place of an analytic-rank-zero theorem for all continuations.
-/

open Complex Filter
open scoped Topology

namespace LeftToSolve.BSD

theorem model234446_rank_four : Module.finrank ℤ model234446Rat.toAffine.Point = 4 := by
  have hm : model234446Rat = Curve234446.curve := by
    ext <;> norm_num [model234446Rat, model234446Int, Curve234446.curve, WeierstrassCurve.map]
  rw [hm]
  exact Curve234446.algebraic_rank_four

private theorem central_zero_excludes_order_zero {L : ℂ → ℂ}
    (ha : AnalyticAt ℂ L 1) (h0 : L 1 = 0) : meromorphicOrderAt L 1 ≠ 0 := by
  apply ne_of_gt
  apply (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).1
  simpa only [h0] using ha.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {1}ᶜ))

theorem weakBSD234446_iff_central_value_and_moment (h : FourierFricke234446) :
    WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
      fourierContinuation234446 h 1 = 0 ∧ secondLogMoment234446 = 0 := by
  let L := fourierContinuation234446 h
  have hA : HasseWeil.HasAnalyticContinuation model234446Rat L :=
    fourierContinuation234446_hasAnalyticContinuation h
  have hM := hA.hasMeromorphicContinuation
  have criterion (h0 : L 1 = 0) :
      WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
        secondLogMoment234446 = 0 := by
    apply weakBSD234446_iff_logSquareMoment h model234446_rank_four
    intro other hOther hOrder
    have hz : meromorphicOrderAt L 1 = 0 :=
      (meromorphicOrderAt_congr (hM.unique hOther 1)).trans hOrder
    exact (central_zero_excludes_order_zero (hA.1 1) h0 hz).elim
  constructor
  · intro hBSD
    obtain ⟨other, hOther, hOrder⟩ := hBSD
    have h4 : meromorphicOrderAt L 1 = 4 := by
      rw [meromorphicOrderAt_congr (hM.unique hOther 1), hOrder, model234446_rank_four]
      rfl
    have h0 : L 1 = 0 := by
      by_contra hne
      have hz : meromorphicOrderAt L 1 = 0 := by
        rw [(hA.1 1).meromorphicOrderAt_eq, (hA.1 1).analyticOrderAt_eq_zero.mpr hne]
        rfl
      norm_num [hz] at h4
    exact ⟨h0, (criterion h0).mp ⟨other,hOther,hOrder⟩⟩
  · rintro ⟨h0, hm⟩
    exact (criterion h0).mpr hm

/-- With the central value given, the ordinary second derivative is the
only remaining central derivative whose vanishing must be proved. -/
theorem weakBSD234446_iff_second_derivative (h : FourierFricke234446)
    (h0 : fourierContinuation234446 h 1 = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
      iteratedDeriv 2 (fourierContinuation234446 h) 1 = 0 := by
  rw [weakBSD234446_iff_central_value_and_moment h, and_iff_right h0,
    show iteratedDeriv 2 (fourierContinuation234446 h) 1 =
      (fourierMellinScale234446 : ℂ) * secondLogMoment234446 from
      fourierContinuation234446_secondDerivative h h0]
  simp [Complex.ofReal_ne_zero.mpr fourierMellinScale234446_pos.ne']

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.model234446_rank_four
#print axioms LeftToSolve.BSD.weakBSD234446_iff_central_value_and_moment
#print axioms LeftToSolve.BSD.weakBSD234446_iff_second_derivative
