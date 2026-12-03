-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# A two-axis sign criterion for the second derivative

The quadratic term has opposite real signs on the two axes and the quartic
term has the same real sign. A local Taylor estimate transfers these signs
to the analytic function. This applies to even completions of weight-two
L-functions, including the remaining analytic equality for 234446.a1.
-/

open Asymptotics Filter Set
open scoped Topology

namespace LeftToSolve.BSD

private theorem leadingTermApproximation {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) {m : ℕ}
    (hLower : ∀ n < m, iteratedDeriv n F 0 = 0) :
    (fun z : ℂ ↦ F z - (iteratedDeriv m F 0 / m.factorial) * z ^ m)
      =o[𝓝 0] fun z ↦ ‖z‖ ^ m := by
  have hPartial (z : ℂ) :
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n F 0 / n.factorial)).partialSum
        (m + 1) z = (iteratedDeriv m F 0 / m.factorial) * z ^ m := by
    simp only [FormalMultilinearSeries.partialSum,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_range_succ]
    have hSum : (∑ n ∈ Finset.range m, z ^ n * (iteratedDeriv n F 0 / n.factorial)) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hLower n (Finset.mem_range.mp hn)]
    rw [hSum, zero_add, mul_comm]
  have h := hF.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (m + 1)
  simp only [zero_add, hPartial] at h
  exact h.trans_isLittleO (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self m))

private theorem positiveAlongUnitRay {F : ℂ → ℂ} {a k : ℂ} {m : ℕ}
    (hF : (fun z : ℂ ↦ F z - a * z ^ m) =o[𝓝 0] fun z ↦ ‖z‖ ^ m) (hk : ‖k‖ = 1)
    (ha : 0 < (a * k ^ m).re) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, 0 < (F ((t : ℂ) * k)).re := by
  obtain ⟨δ, hδ, hBound⟩ := Metric.eventually_nhds_iff.mp
    (hF.bound (half_pos ha))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hNorm : ‖(t : ℂ) * k‖ = t := by
    rw [norm_mul, hk, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  have hDist : dist ((t : ℂ) * k) 0 < δ := by simpa only [dist_zero_right, hNorm] using ht.2
  have hRest := (Complex.abs_re_le_norm _).trans (hBound hDist)
  rw [Complex.sub_re, hNorm, Real.norm_of_nonneg (pow_nonneg ht.1.le _)] at hRest
  have hMain : (a * (((t : ℂ) * k) ^ m)).re = t ^ m * (a * k ^ m).re := by
    rw [mul_pow, ← Complex.ofReal_pow, show a * ((↑(t ^ m) : ℂ) * k ^ m) =
      (↑(t ^ m) : ℂ) * (a * k ^ m) by ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hMain] at hRest
  nlinarith [(abs_le.mp hRest).1, mul_pos (pow_pos ht.1 m) ha]

/-- At an analytic center with vanishing constant and odd terms through order
three, a real second derivative and a positive fourth derivative in the real
part, both axis signs are eventually nonnegative exactly at order four. -/
theorem analyticAt_twoAxes_nonneg_iff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (h0 : F 0 = 0) (h1 : iteratedDeriv 1 F 0 = 0) (h3 : iteratedDeriv 3 F 0 = 0)
    (h2Real : (iteratedDeriv 2 F 0).im = 0) (h4 : 0 < (iteratedDeriv 4 F 0).re) :
    (∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
      0 ≤ (F (t : ℂ)).re ∧ 0 ≤ (F ((t : ℂ) * Complex.I)).re) ↔
      iteratedDeriv 2 F 0 = 0 := by
  have hLower2 (n : ℕ) (hn : n < 2) : iteratedDeriv n F 0 = 0 := by
    interval_cases n
    · simpa using h0
    · exact h1
  constructor
  · rintro ⟨δ, hδ, hAxis⟩
    by_contra h2
    have h2re : (iteratedDeriv 2 F 0).re ≠ 0 := fun h ↦
      h2 (Complex.ext (by simpa using h) (by simpa using h2Real))
    let a := iteratedDeriv 2 F 0 / (Nat.factorial 2 : ℂ)
    have hApp : (fun z : ℂ ↦ -F z - (-a) * z ^ 2)
        =o[𝓝 0] fun z ↦ ‖z‖ ^ 2 := by
      have h := (leadingTermApproximation hF hLower2).neg_left
      have hEq (z : ℂ) : -(F z - a * z ^ 2) = -F z - (-a) * z ^ 2 := by ring
      change (fun z : ℂ ↦ -(F z - a * z ^ 2)) =o[𝓝 0] (fun z ↦ ‖z‖ ^ 2) at h
      simpa only [hEq] using h
    have hNoNegative {k : ℂ} (hk : ‖k‖ = 1)
        (hNonneg : ∀ t ∈ Ioo (0 : ℝ) δ, 0 ≤ (F ((t : ℂ) * k)).re)
        (hPos : 0 < (-a * k ^ 2).re) : False := by
      obtain ⟨ε, hε, h⟩ := positiveAlongUnitRay hApp hk hPos
      let t := min δ ε / 2
      have hm := lt_min hδ hε
      have ht0 : 0 < t := div_pos hm (by norm_num)
      have ht := div_lt_self hm (by norm_num : (1 : ℝ) < 2)
      have htδ : t ∈ Ioo 0 δ := ⟨ht0, ht.trans_le (min_le_left _ _)⟩
      have htε : t ∈ Ioo 0 ε := ⟨ht0, ht.trans_le (min_le_right _ _)⟩
      exact not_lt_of_ge (hNonneg t htδ) (by simpa using h t htε)
    obtain hneg | hpos := lt_or_gt_of_ne h2re
    · refine hNoNegative (k := 1) (by simp) (fun t ht ↦ by simpa using (hAxis t ht).1) ?_
      simp [a, Nat.factorial]
      linarith
    · refine hNoNegative (k := Complex.I) (by simp) (fun t ht ↦ (hAxis t ht).2) ?_
      simp [a, Nat.factorial, Complex.I_sq]
      linarith
  · intro h2
    have hLower4 (n : ℕ) (hn : n < 4) : iteratedDeriv n F 0 = 0 := by
      interval_cases n
      · simpa using h0
      · exact h1
      · exact h2
      · exact h3
    have hApp := leadingTermApproximation hF hLower4
    obtain ⟨δ, hδ, hPos⟩ := positiveAlongUnitRay hApp (k := 1) (by simp)
      (by simpa [Complex.div_re, Nat.factorial] using h4)
    obtain ⟨ε, hε, hIm⟩ := positiveAlongUnitRay hApp (k := Complex.I) (by simp)
      (by simpa [show Complex.I ^ 4 = 1 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num,
        Complex.div_re, Nat.factorial] using h4)
    refine ⟨min δ ε, lt_min hδ hε, fun t ht ↦ ?_⟩
    exact ⟨(by simpa using hPos t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ :
      0 < (F (t : ℂ)).re).le, (hIm t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).le⟩

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.analyticAt_twoAxes_nonneg_iff
