-- SPDX-License-Identifier: Apache-2.0
import CentralWindingSeries234446
import ActualQuarticMoment234446

/-! The folded Mellin integral at the central point is the exponentially
convergent winding series. A period-lattice relation turns its certified
enclosure into a central zero. -/

open MeasureTheory Set Complex

namespace LeftToSolve.BSD.Winding234446

private noncomputable abbrev α : ℝ := fourierMellinScale234446
private noncomputable abbrev a (i : ℕ) : ℝ := model234446Rat.LFunction (i+1)
private noncomputable def term (i : ℕ) (t : ℝ) : ℝ := α * a i * Real.exp (-(α * ((i+1:ℕ):ℝ))*t)

private theorem exponent_neg (n : ℕ) : -(α * ((n+1:ℕ):ℝ)) < 0 :=
  neg_lt_zero.mpr (mul_pos fourierMellinScale234446_pos (by positivity))

private theorem exp_at_one (n : ℕ) : Real.exp (-(α*((n+1:ℕ):ℝ))) = q^(n+1) := by
  rw [show -(α*((n+1:ℕ):ℝ)) = ((n+1:ℕ):ℝ) * (-α) by ring, Real.exp_nat_mul]
  rfl

private theorem integrated_term (c : ℝ) (n : ℕ) :
    (∫ t in Ioi (1:ℝ), α*c*Real.exp (-(α*((n+1:ℕ):ℝ))*t)) = c*q^(n+1) / ((n+1:ℕ):ℝ) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (exponent_neg n), mul_one, exp_at_one]
  have ha : α ≠ 0 := fourierMellinScale234446_pos.ne'
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp [ha,hn]

private theorem fourier_integral :
    (∫ t in Ioi (1:ℝ), ∑' i : ℕ, term i t) = ∑' i : ℕ, a i * q^(i+1) / ((i+1:ℕ):ℝ) := by
  have hint (i : ℕ) : IntegrableOn (term i) (Ioi (1:ℝ)) :=
    (integrableOn_exp_mul_Ioi (exponent_neg i) 1).const_mul (α*a i)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr fourierMellinScale234446_pos)
  have normIntegral (i : ℕ) : (∫ t in Ioi (1:ℝ), ‖term i t‖) = |a i| * q^(i+1) / ((i+1:ℕ):ℝ) := by
    simp only [term, Real.norm_eq_abs, abs_mul, abs_of_pos fourierMellinScale234446_pos,
      abs_of_pos (Real.exp_pos _)]
    exact integrated_term _ _
  have hsum : Summable (fun i : ℕ ↦ ∫ t in Ioi (1:ℝ), ‖term i t‖) := by
    apply Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun t ↦ norm_nonneg _) _
      ((summable_geometric_of_lt_one hq0.le hq1).mul_right q)
    intro i
    rw [normIntegral, ← pow_succ]
    have hn : (0:ℝ) < ((i+1:ℕ):ℝ) := by positivity
    have hb : |a i| ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast model234446_LFunction_abs_le_index (i+1)
    apply (div_le_iff₀ hn).mpr
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hb (pow_nonneg hq0.le (i+1))
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun i ↦ integrated_term _ i

private theorem integrand_eq (h : FourierFricke234446) {t : ℝ} (ht : 1 < t) :
    (α:ℂ) * (fourierPair234446 h).f t = ((∑' i : ℕ, term i t : ℝ):ℂ) := by
  rw [fourierPair234446_eq_normalized h (zero_lt_one.trans ht), ← Complex.ofReal_mul]
  congr 1
  unfold normalizedFourier
  rw [← mul_assoc, ← tsum_mul_left]
  apply tsum_congr
  intro i
  have he : Real.exp (-(α*((i+1:ℕ):ℝ))*t) = (qConductor 234446 t)^(i+1) := by
    rw [show -(α*((i+1:ℕ):ℝ))*t = ((i+1:ℕ):ℝ) * (-α*t) by ring, Real.exp_nat_mul]
    rfl
  rw [term, he, pow_succ]
  ring

/-- The completed Mellin normalization gives the ordinary central value
as the real winding series of the arithmetic Fourier coefficients. -/
theorem central_value_eq_winding (h : FourierFricke234446) :
    fourierContinuation234446 h 1 = (winding : ℂ) := by
  let P := fourierPair234446 h
  have hfold := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.central_derivative_eq_tail_logMoment
    (fourierPair234446_isStrong h) (show P.k = 2 from rfl) (show P.g = P.f from rfl) 0
  have heps : P.ε = 1 := rfl
  change iteratedDeriv 0 P.Λ 1 = (1+P.ε*(-1:ℂ)^0)* ∫ t in Ioi (1:ℝ), Real.log t^0 • P.f t at hfold
  simp only [iteratedDeriv_zero, pow_zero, heps, mul_one, one_smul, one_add_one_eq_two] at hfold
  have hscaled : (α:ℂ) * (∫ t in Ioi (1:ℝ), P.f t) =
      ((∫ t in Ioi (1:ℝ), ∑' i : ℕ, term i t : ℝ):ℂ) := by
    rw [← integral_const_mul]
    calc (∫ t in Ioi (1:ℝ), (α:ℂ)*P.f t) = ∫ t in Ioi (1:ℝ), ((∑' i : ℕ, term i t : ℝ):ℂ) :=
           setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ integrand_eq h ht
      _ = _ := integral_ofReal (𝕜 := ℂ)
  change (α:ℂ)^(1:ℂ) * (Complex.Gamma 1)⁻¹ * P.Λ 1 = _
  rw [Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one, hfold,
    show (α:ℂ)*(2 * ∫ t in Ioi (1:ℝ), P.f t) = 2*((α:ℂ)* ∫ t in Ioi (1:ℝ), P.f t) by ring,
    hscaled, fourier_integral, winding_expression, Complex.ofReal_mul]
  norm_num

theorem central_value_norm_lt (h : FourierFricke234446) :
    ‖fourierContinuation234446 h 1‖ < (1:ℝ)/200 := by
  simpa only [central_value_eq_winding h, Complex.norm_real, Real.norm_eq_abs] using winding_abs_lt

theorem central_value_zero_of_half_period (h : FourierFricke234446) {period : ℝ}
    (hp : (1:ℝ)/100 ≤ period) (hlattice : ∃ z : ℤ, 2 * winding = (z:ℝ) * period) :
    fourierContinuation234446 h 1 = 0 := by
  rw [central_value_eq_winding h, winding_eq_zero_of_half_period hp hlattice, Complex.ofReal_zero]

end LeftToSolve.BSD.Winding234446

#print axioms LeftToSolve.BSD.Winding234446.central_value_eq_winding
#print axioms LeftToSolve.BSD.Winding234446.central_value_norm_lt
#print axioms LeftToSolve.BSD.Winding234446.central_value_zero_of_half_period
