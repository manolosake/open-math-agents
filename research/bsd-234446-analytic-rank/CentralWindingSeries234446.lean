-- SPDX-License-Identifier: Apache-2.0
import ActualFourierMellin234446

/-! A directed enclosure for the central winding series. The numerical
part uses the 900 Euler coefficients already verified for 234446.a1.
The exponential estimates at half the conductor scale are from the
quartic moment certificate of PR 140030. -/

namespace LeftToSolve.BSD.Winding234446

private def halfScale : ℤ := 10000000000
private def halfLo : ℤ := 9935327401
private def halfHi : ℤ := 9935327402
private noncomputable def halfExponent : ℝ := -Real.pi / Real.sqrt 234446

private theorem halfExponent_bounds :
    -(0.006488263200375 : ℝ) ≤ halfExponent ∧ halfExponent ≤ -0.006488263200374 := by
  have hlo : (484.19624120804572805 : ℝ) < Real.sqrt 234446 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 234446 < (484.19624120804572806 : ℝ) :=
    Real.sqrt_lt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hpos : 0 < Real.sqrt (234446 : ℝ) := by positivity
  change _ ≤ -Real.pi / Real.sqrt 234446 ∧ -Real.pi / Real.sqrt 234446 ≤ _
  constructor
  · apply (le_div_iff₀ hpos).mpr
    have h₁ := mul_le_mul_of_nonpos_left hlo.le (show -(0.006488263200375 : ℝ) ≤ 0 by norm_num)
    linarith [Real.pi_lt_d20]
  · apply (div_le_iff₀ hpos).mpr
    have h₁ := mul_le_mul_of_nonpos_left hhi.le (show -(0.006488263200374 : ℝ) ≤ 0 by norm_num)
    linarith [Real.pi_gt_d20]

private theorem qBase_bounds :
    (halfLo : ℝ) ≤ (halfScale : ℝ) * Real.exp halfExponent ∧
      (halfScale : ℝ) * Real.exp halfExponent ≤ (halfHi : ℝ) := by
  obtain ⟨hl, hu⟩ := halfExponent_bounds
  have h₁ := (abs_le.mp (Real.exp_bound (x := -(0.006488263200375 : ℝ))
    (by norm_num) (n := 6) (by decide))).1
  have h₂ := (abs_le.mp (Real.exp_bound (x := -(0.006488263200374 : ℝ))
    (by norm_num) (n := 6) (by decide))).2
  have h₃ := Real.exp_le_exp.mpr hl
  have h₄ := Real.exp_le_exp.mpr hu
  norm_num [halfLo, halfHi, halfScale, Finset.sum_range_succ, Nat.factorial] at h₁ h₂ ⊢
  constructor <;> linarith


private def scale : ℤ := 10000000
private def qLo : ℤ := 9871073
private def qHi : ℤ := 9871074

noncomputable def q : ℝ := Real.exp (-fourierMellinScale234446)

private theorem q_bounds : (qLo : ℝ) ≤ (scale : ℝ) * q ∧ (scale : ℝ) * q ≤ (qHi : ℝ) := by
  obtain ⟨hl, hh⟩ := qBase_bounds
  have he : q = (Real.exp halfExponent) ^ 2 := by
    unfold q halfExponent fourierMellinScale234446
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  norm_num [halfLo, halfHi, halfScale, scale, qLo, qHi] at hl hh ⊢
  constructor <;> nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.9935327401)
    (by linarith [hl] : (0.9935327401:ℝ) ≤ Real.exp halfExponent),
    mul_self_le_mul_self (Real.exp_pos halfExponent).le
      (by linarith [hh] : Real.exp halfExponent ≤ 0.9935327402)]

private theorem down (z d : ℤ) (hd : 0 < d) : ((z / d : ℤ) : ℝ) ≤ (z : ℝ) / d := by
  apply (le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
  exact_mod_cast Int.ediv_mul_le z hd.ne'

private theorem up (z d : ℤ) (hd : 0 < d) : (z : ℝ) / d ≤ ((-((-z) / d) : ℤ) : ℝ) := by
  have h := down (-z) d hd
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private def coeffInt (n : ℕ) : ℤ := FourierPrefix234446.stored[n]?.getD 0
private noncomputable def coeff (k : ℕ) : ℝ := (model234446Rat.LFunction (k + 1) : ℝ) / (k+1 : ℕ)

private def box : ℕ → ℕ → ℤ × ℤ
  | 0, _ => (0, 0)
  | m+1, k =>
    let (lo, hi) := box m (k+1)
    let top := coeffInt (k+1) * scale
    let den : ℤ := (k+1 : ℕ)
    (top / den + (min (lo*qLo) (lo*qHi)) / scale,
      -((-top) / den) - (-(max (hi*qLo) (hi*qHi))) / scale)

private noncomputable def poly : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, k => coeff k + q * poly m (k+1)

private theorem grow_lo (lo : ℤ) :
    (min (lo*qLo) (lo*qHi) : ℤ) / (scale:ℝ) ≤ lo * q := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  obtain ⟨hl,hh⟩ := q_bounds
  apply (div_le_iff₀ hp).mpr
  push_cast
  by_cases h : (0:ℝ) ≤ lo
  · exact (min_le_left _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hl h])
  · exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonpos_left hh (le_of_not_ge h)])

private theorem grow_hi (hi : ℤ) :
    hi * q ≤ (max (hi*qLo) (hi*qHi) : ℤ) / (scale:ℝ) := by
  have hp : (0:ℝ) < (scale:ℝ) := by norm_num [scale]
  obtain ⟨hl,hh⟩ := q_bounds
  apply (le_div_iff₀ hp).mpr
  push_cast
  by_cases h : (0:ℝ) ≤ hi
  · exact (show _ ≤ (hi:ℝ)*qHi by nlinarith [mul_le_mul_of_nonneg_left hh h]).trans (le_max_right _ _)
  · exact (show _ ≤ (hi:ℝ)*qLo by nlinarith [mul_le_mul_of_nonpos_left hl (le_of_not_ge h)]).trans (le_max_left _ _)

private theorem box_sound (m k : ℕ) (hk : k+m ≤ 900) :
    ((box m k).1:ℝ) ≤ (scale:ℝ) * poly m k ∧ (scale:ℝ) * poly m k ≤ ((box m k).2:ℝ) := by
  induction m generalizing k with
  | zero => simp [box, poly]
  | succ m ih =>
    have H := ih (k+1) (by omega)
    have hn : 0 < ((k+1:ℕ):ℤ) := by positivity
    have hD : 0 < scale := by decide
    have hcoeff := model234446_LFunction_prefix (k+1) (by omega)
    change model234446Rat.LFunction (k+1) = coeffInt (k+1) at hcoeff
    have hstep : (scale:ℝ) * coeff k = ((coeffInt (k+1) * scale : ℤ):ℝ) / ((k+1:ℕ):ℤ) := by
      unfold coeff
      rw [hcoeff]
      push_cast
      ring
    have hq : 0 ≤ q := (Real.exp_pos _).le
    have lo := (down (min ((box m (k+1)).1*qLo) ((box m (k+1)).1*qHi)) scale hD).trans (grow_lo _)
    have hi := (grow_hi (box m (k+1)).2).trans (up _ scale hD)
    have l := down (coeffInt (k+1)*scale) _ hn
    have u := up (coeffInt (k+1)*scale) _ hn
    simp only [box, poly, mul_add, hstep, Int.cast_add, Int.cast_sub, Int.cast_neg]
    push_cast at hi lo l u ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right H.1 hq]
    · nlinarith [mul_le_mul_of_nonneg_right H.2 hq]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem evaluated : box 900 0 = (-50,144) := by decide +kernel

private theorem finite_part : |poly 900 0| ≤ (1:ℝ)/50000 := by
  have h := box_sound 900 0 (by decide)
  rw [evaluated] at h
  norm_num [scale] at h
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

private theorem q_pos : 0 < q := Real.exp_pos _

private theorem q_le : q ≤ (79:ℝ)/80 := by
  have h := q_bounds.2
  norm_num [scale, qHi] at h
  linarith

private theorem coeff_abs (k : ℕ) : |coeff k| ≤ 1 := by
  have h : |(model234446Rat.LFunction (k+1) : ℝ)| ≤ ((k+1:ℕ):ℝ) := by
    exact_mod_cast model234446_LFunction_abs_le_index (k+1)
  rw [coeff, abs_div, abs_of_pos (by positivity : (0:ℝ) < ((k+1:ℕ):ℝ))]
  exact (div_le_one (by positivity)).2 h

private theorem geom : Summable fun n : ℕ ↦ q^n :=
  summable_geometric_of_lt_one q_pos.le (q_le.trans_lt (by norm_num))

private theorem term_bound (k n : ℕ) : ‖coeff (k+n) * q^n‖ ≤ q^n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos q_pos]
  exact mul_le_of_le_one_left (pow_nonneg q_pos.le _) (coeff_abs _)

private theorem coeff_summable (k : ℕ) : Summable fun n : ℕ ↦ coeff (k+n) * q^n :=
  Summable.of_norm_bounded geom (term_bound k)

private noncomputable def series (k : ℕ) : ℝ := ∑' n : ℕ, coeff (k+n) * q^n

private theorem series_abs (k : ℕ) : |series k| ≤ 80 := by
  have hs := (coeff_summable k).norm
  calc |series k| ≤ ∑' n : ℕ, ‖coeff (k+n)*q^n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, q^n := hs.tsum_le_tsum (term_bound k) geom
    _ = (1-q)⁻¹ := tsum_geometric_of_lt_one q_pos.le (q_le.trans_lt (by norm_num))
    _ ≤ 80 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith [q_le] : 0 < 1-q)]
      linarith [q_le]

private theorem series_step (k : ℕ) : series k = coeff k + q * series (k+1) := by
  rw [series, (coeff_summable k).tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, mul_one]
  congr 1
  unfold series
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [show k+(i+1) = k+1+i by omega, pow_succ]
  ring

private theorem series_split (m k : ℕ) : series k = poly m k + q^m * series (k+m) := by
  induction m generalizing k with
  | zero => simp [poly]
  | succ m ih =>
    calc series k = coeff k + q * series (k+1) := series_step k
      _ = poly (m+1) k + q^(m+1)*series (k+(m+1)) := by
        rw [ih (k+1), poly, pow_succ, show k+(m+1) = k+1+m by omega]
        ring

/-- The central winding series in the convention 2 Σ aₙ exp(−2πn/√N)/n. -/
noncomputable def winding : ℝ := 2 * q * series 0

theorem winding_expression : winding = 2 * ∑' n : ℕ,
    (model234446Rat.LFunction (n+1) : ℝ) * q^(n+1) / ((n+1:ℕ):ℝ) := by
  rw [winding, mul_assoc, series, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  simp only [Nat.zero_add, coeff, pow_succ]
  ring

/-- A rational enclosure for the full series, using the arithmetic
coefficients of the curve and a geometric bound for every omitted term. -/
theorem winding_abs_lt : |winding| < (1:ℝ)/200 := by
  have hx : (79/80:ℝ)^900 < 1/40000 := by
    have hr : (79/80:ℚ)^900 < 1/40000 := by decide +kernel
    have hcast : (((79/80:ℚ)^900:ℚ):ℝ) < ((1/40000:ℚ):ℝ) := Rat.cast_lt.mpr hr
    push_cast at hcast
    exact hcast
  have hb : q^900 ≤ (79/80:ℝ)^900 := pow_le_pow_left₀ q_pos.le q_le _
  have ht : |q^900 * series (0+900)| ≤ (1:ℝ)/500 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg q_pos.le _)]
    calc q^900 * |series (0+900)| ≤ ((1:ℝ)/40000)*80 :=
          mul_le_mul (hb.trans hx.le) (series_abs _) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hg : |series 0| ≤ (1:ℝ)/50000 + 1/500 := by
    rw [series_split 900 0]
    exact (abs_add_le _ _).trans (add_le_add finite_part ht)
  rw [winding, abs_mul, abs_mul, abs_of_pos q_pos, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc 2*q*|series 0| ≤ (2*1)*((1:ℝ)/50000+1/500) :=
        mul_le_mul (by linarith [q_le]) hg (abs_nonneg _) (by norm_num)
    _ < _ := by norm_num

/-- Under a half-period lattice relation, the enclosure isolates zero. -/
theorem winding_eq_zero_of_half_period {period : ℝ} (hp : (1:ℝ)/100 ≤ period)
    (h : ∃ z : ℤ, 2 * winding = (z:ℝ) * period) : winding = 0 := by
  obtain ⟨z,hz⟩ := h
  have hb := abs_lt.mp winding_abs_lt
  by_cases hzero : z=0
  · rw [hzero, Int.cast_zero, zero_mul] at hz
    linarith
  · rcases lt_or_gt_of_ne hzero with hneg | hpos
    · have hn : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ period)]
    · have hn : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [mul_le_mul_of_nonneg_right hn (by linarith : 0 ≤ period)]

end LeftToSolve.BSD.Winding234446

#print axioms LeftToSolve.BSD.Winding234446.winding_abs_lt
#print axioms LeftToSolve.BSD.Winding234446.winding_eq_zero_of_half_period
