import OMAStatements.S_mo_234106

open Filter MeasureTheory Set
open scoped Topology

namespace EulerDeletion

/-- The common-zero tail identity forces an explicit lower bound on the best
constant in the weighted partial sum bound at each cutoff R. -/
theorem lower_bound_from_tail {R ε K : ℝ} {z : ℂ} (hR : 1 ≤ R) (hε : 0 < ε)
    (hz : 2 * ε < z.re) (B : ℝ → ℂ)
    (hK : ∀ t : ℝ, R < t → ‖B t‖ ≤ K * t ^ ε)
    (hzero : (z - (ε : ℂ)) * (∫ t : ℝ in Ioi R,
      (B t - 1) * (t : ℂ) ^ (-((z - (ε : ℂ)) + 1))) = -1) :
    1 ≤ ‖z - (ε : ℂ)‖ * (K + 1) * R ^ (2 * ε - z.re) / (z.re - 2 * ε) := by
  let w := z - (ε : ℂ)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have he : 2 * ε - z.re - 1 < -1 := by linarith
  have hI : ‖∫ t : ℝ in Ioi R, (B t - 1) * (t : ℂ) ^ (-(w + 1))‖ ≤
      ∫ t : ℝ in Ioi R, (K + 1) * t ^ (2 * ε - z.re - 1) := by
    refine norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt he hR0).const_mul (K + 1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := hR.trans ht.le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hs : ‖B t - 1‖ ≤ (K + 1) * t ^ ε := by
      calc
        _ ≤ ‖B t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ K * t ^ ε + t ^ ε := add_le_add (hK t ht) (by simpa using Real.one_le_rpow ht1 hε.le)
        _ = _ := by ring
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re, Complex.add_re,
      Complex.one_re]
    calc
      _ ≤ ((K + 1) * t ^ ε) * t ^ (-(w.re + 1)) :=
        mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg ht0.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add ht0]; congr 2; change ε + -(z.re - ε + 1) = _; ring
  have integraleq : (∫ t : ℝ in Ioi R, (K + 1) * t ^ (2 * ε - z.re - 1)) =
      (K + 1) * R ^ (2 * ε - z.re) / (z.re - 2 * ε) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt he hR0]
    simp only [sub_add_cancel]
    rw [show 2 * ε - z.re = -(z.re - 2 * ε) by ring, neg_div_neg_eq]
    ring
  rw [integraleq] at hI
  have hn := congrArg norm hzero
  simp only [norm_neg, norm_one, norm_mul] at hn
  calc
    1 = _ := hn.symm
    _ ≤ ‖z - (ε : ℂ)‖ * ((K + 1) * R ^ (2 * ε - z.re) / (z.re - 2 * ε)) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = _ := by ring

end EulerDeletion
