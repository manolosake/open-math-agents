-- SPDX-License-Identifier: Apache-2.0
import CentralAxisSigns
import FormalConjectures.Millennium.BSD

/-!
# Weak BSD in rank four via two Mellin inequalities

An analytic ordinary L-function and its even Mellin completion have the same
order at one when the completion factor is analytic and nonzero at one.
The two sign inequalities give a criterion for order four under these
hypotheses, a central zero, and a positive quartic derivative.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace LeftToSolve.BSD

theorem weakBSD_four_iff_twoMellinSigns
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (hRank : Module.finrank ℤ E.Point = 4)
    {L C : ℂ → ℂ} (hL : HasseWeil.HasAnalyticContinuation E L) (hL0 : L 1 = 0)
    (hC : AnalyticAt ℂ C 1) (hC0 : C 1 ≠ 0) {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hsign : P.ε = 1) (hself : P.g = P.f)
    (hComp : P.Λ =ᶠ[𝓝 (1 : ℂ)] C * L) (hReal : ∀ u > 0, (P.f u).im = 0)
    (hFourth : 0 < (iteratedDeriv 4 P.Λ 1).re) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ,
        0 ≤ (∫ u in Ioi (1 : ℝ), Real.cosh (x * Real.log u) * (P.f u).re) ∧
        0 ≤ (∫ u in Ioi (1 : ℝ), Real.cos (x * Real.log u) * (P.f u).re) := by
  have hCenter : P.Λ 1 = 0 := by simpa [hL0] using hComp.self_of_nhds
  have hOdd := strongEvenCompletion_odd_derivative hP hk hsign hself
  have hSecond := strongEvenCompletion_second_eq_factor_mul hP hk hsign hself
    (hL.1 1) hL0 hC hC0 hComp
  have hOrder : analyticOrderAt P.Λ 1 = analyticOrderAt L 1 := by
    rw [analyticOrderAt_congr hComp, analyticOrderAt_mul hC (hL.1 1),
      hC.analyticOrderAt_eq_zero.mpr hC0, zero_add]
  have hFourthNe : iteratedDeriv 4 P.Λ 1 ≠ 0 := by
    intro hz
    norm_num [hz] at hFourth
  have hOrderTest : analyticOrderAt P.Λ 1 = ((4 : ℕ) : ℕ∞) ↔
      iteratedDeriv 2 P.Λ 1 = 0 := by
    rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (n := 4) (hP.differentiable_Λ.analyticAt 1)]
    refine ⟨fun h ↦ h.1 2 (by decide), fun h ↦ ⟨?_, hFourthNe⟩⟩
    intro k hk'
    interval_cases k
    · simpa using hCenter
    · exact hOdd 1 (by norm_num)
    · exact h
    · exact hOdd 3 (by norm_num)
  have hMer := hL.hasMeromorphicContinuation
  have hBSD : WeierstrassCurve.Affine.NumberField.WeakBSD E ↔ meromorphicOrderAt L 1 = 4 := by
    rw [WeierstrassCurve.Affine.NumberField.WeakBSD, hRank]
    refine ⟨?_, fun h ↦ ⟨L, hMer, h⟩⟩
    rintro ⟨other, hOther, hOrderOther⟩
    rwa [meromorphicOrderAt_congr (hMer.unique hOther 1)]
  rw [hBSD, (hL.1 1).meromorphicOrderAt_eq, ← hOrder]
  change (analyticOrderAt P.Λ 1).map (Nat.cast : ℕ → ℤ) = ((4 : ℤ) : WithTop ℤ) ↔ _
  rw [show ((4 : ℤ) : WithTop ℤ) = ((4 : ℕ) : ℕ∞).map (Nat.cast : ℕ → ℤ) from
    (ENat.map_natCast (Nat.cast : ℕ → ℤ) 4).symm, ENat.map_natCast_inj, hOrderTest, hSecond]
  simpa [hC0] using
    (strongEvenCompletion_twoMellinSigns_iff_second_eq_zero hP hk hsign hself hReal hFourth
      (hL.1 1) hL0 hC hC0 hComp).symm

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.weakBSD_four_iff_twoMellinSigns
