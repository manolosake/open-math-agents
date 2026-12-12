import OMAStatements.S_mo_90440
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open Filter Real
open scoped Topology
namespace OMA.Sphere
variable {p : ℝ}

private theorem power (hp : 2 ≤ p) (x : ℝ) :
    p * |x| ^ (p - 2) * x * x = p * |x| ^ p := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow (show p ≠ 0 by linarith)]
  rw [Real.rpow_sub (abs_pos.mpr hx), Real.rpow_two, sq_abs]
  field_simp

private theorem twice (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p * |t| ^ (p - 2) * t)
      (p * (p - 1) * |x| ^ (p - 2)) x := by
  by_cases hx : x = 0
  · subst x
    have hc := ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp
      continuous_abs).const_mul p
    have h0 : p * (p - 1) * |(0:ℝ)| ^ (p - 2) = p * |(0:ℝ)| ^ (p - 2) := by
      rcases hp.eq_or_lt with rfl | h
      · norm_num
      · simp [Real.zero_rpow (sub_pos.mpr h).ne']
    rw [hasDerivAt_iff_tendsto_slope_zero, h0]
    refine (hc.continuousAt.continuousWithinAt (s := {(0:ℝ)}ᶜ)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [Function.comp_apply, zero_add, mul_zero, sub_zero, smul_eq_mul]
    field_simp
  · have H := ((hasDerivAt_abs_rpow x (show 1 < p by linarith)).const_mul p).div
      (hasDerivAt_id' x) hx
    have E : (p * (p * |x| ^ (p - 2) * x) * x - p * |x| ^ p * 1) / x ^ 2 =
        p * (p - 1) * |x| ^ (p - 2) := by
      rw [← power hp x]
      field_simp
    rw [E] at H
    apply H.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx] with t ht using (eq_div_iff ht).mpr (power hp t)

private theorem smooth (hp : 2 ≤ p) : ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  have H (t : ℝ) := hasDerivAt_abs_rpow t (show 1 < p by linarith)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (H t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t : ℝ => |t| ^ p) = _ from funext (fun t => (H t).deriv),
    contDiff_one_iff_deriv]
  refine ⟨fun t => (twice hp t).differentiableAt, ?_⟩
  rw [show deriv (fun t : ℝ => p * |t| ^ (p - 2) * t) = _ from
    funext (fun t => (twice hp t).deriv)]
  exact ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs).const_mul _

private theorem gradient (hp : 2 ≤ p) (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, |y i| ^ p)
      (∑ i : Fin n, (p * |x i| ^ (p - 2) * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  apply HasFDerivAt.fun_sum
  intro i _
  exact (hasDerivAt_abs_rpow (x i) (show 1 < p by linarith)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

variable {n : ℕ}
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable def arc (b v : E n) (t : ℝ) :=
  if ‖v‖ = 0 then b else cos (‖v‖ * t) • b + (sin (‖v‖ * t) / ‖v‖) • v

private theorem great (b v : E n) (hb : ‖b‖ = 1) (hv : inner ℝ b v = 0) :
    (∀ t : ℝ, ‖arc b v t‖ = 1) ∧ arc b v 0 = b ∧ HasDerivAt (arc b v) v 0 ∧
    ∀ t, HasDerivAt (fun s => deriv (arc b v) s) (-(‖v‖ ^ 2) • arc b v t) t := by
  by_cases h : ‖v‖ = 0
  · rw [norm_eq_zero.mp h]
    unfold arc
    simpa [hb] using
      (show HasDerivAt (fun _ : ℝ => b) 0 0 ∧
          ∀ t, HasDerivAt (fun _ : ℝ => (0 : E n)) 0 t from
        ⟨hasDerivAt_const _ _, fun t => hasDerivAt_const _ _⟩)
  let w := ‖v‖
  have hw : w ≠ 0 := h
  let d := fun t : ℝ => (-(sin (w*t) * w)) • b + cos (w*t) • v
  have first (t : ℝ) : HasDerivAt (arc b v) (d t) t := by
    have H := (hasDerivAt_id' t).const_mul w
    have H' := (H.cos.smul_const b).add ((H.sin.div_const w).smul_const v)
    unfold arc
    simpa [h, d, w, neg_mul, mul_div_cancel_right₀ _ h] using! H'
  refine ⟨?_, by simp [arc, h], by simpa [d] using first 0, ?_⟩
  · intro t
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [arc, if_neg h, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      hv, norm_smul, norm_smul, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
    simp
  · intro t
    rw [show (fun s => deriv (arc b v) s) = d from funext fun s => (first s).deriv]
    have H := (hasDerivAt_id' t).const_mul w
    have H' := ((H.sin.mul_const w).neg.smul_const b).add (H.cos.smul_const v)
    have eq : -(w ^ 2) • arc b v t =
        -(cos (w*t) * (w*1) * w) • b + (-sin (w*t) * (w*1)) • v := by
      rw [arc, if_neg h, smul_add, smul_smul, smul_smul]
      change (-(w ^ 2) * cos (w*t)) • b + (-(w ^ 2) * (sin (w*t) / w)) • v = _
      congr 2 <;> field_simp
    rw [show -(‖v‖ ^ 2) • arc b v t = _ from eq]
    exact H'

private theorem extrapolate (a b : E n) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hi : -1 < inner ℝ a b) :
    ∃ v : E n, inner ℝ b v = 0 ∧
      (if ‖-v‖ = 0 then b else cos ‖-v‖ • b + (sin ‖-v‖ / ‖-v‖) • (-v)) = a ∧
      let c := if ‖v‖ = 0 then b else cos ‖v‖ • b + (sin ‖v‖ / ‖v‖) • v
      c = (2 * inner ℝ a b) • b - a ∧ ‖c‖ = 1 ∧ inner ℝ c b = inner ℝ a b := by
  let q := inner ℝ a b
  have hq : q ≤ 1 := by simpa [ha, hb] using real_inner_le_norm a b
  have hab : inner ℝ b a = q := real_inner_comm _ _
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hn : ‖(2*q) • b - a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb, mul_one, sq_abs,
      real_inner_smul_left, hab, ha]
    ring
  have he : inner ℝ ((2*q) • b - a) b = q := by
    rw [inner_sub_left, real_inner_smul_left, hbb]
    change 2*q*1-q=q
    ring
  rcases hq.eq_or_lt with e | lt
  · have eq : a = b := by
      have z := norm_sub_sq_real a b
      rw [ha, hb, show inner ℝ a b = 1 from e] at z
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a-b)] : ‖a-b‖=0))
    subst a
    refine ⟨0, by simp, by simp, ?_⟩
    simp [two_smul ℝ b, hb]
  let u := q • b - a
  have hu : inner ℝ b u = 0 := by
    rw [show u = q • b - a from rfl, inner_sub_right, real_inner_smul_right, hbb, hab]
    ring
  have hsq : ‖u‖ ^ 2 = 1-q^2 := by
    unfold u
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hb, mul_one, sq_abs,
      real_inner_smul_left, hab, ha]
    ring
  have pos : 0 < ‖u‖ := by
    have z : 0 < (1-q)*(1+q) := mul_pos (by linarith) (by change -1 < q at hi; linarith)
    nlinarith [norm_nonneg u]
  let t := arccos q
  have ht : 0 < t := Real.arccos_pos.mpr lt
  have hc : cos t = q := Real.cos_arccos hi.le lt.le
  have hs : sin t = ‖u‖ := by rw [show t = arccos q from rfl, Real.sin_arccos, ← hsq, Real.sqrt_sq pos.le]
  let v := (t / ‖u‖) • u
  have hv : ‖v‖ = t := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht pos), div_mul_cancel₀ _ pos.ne']
  have ec : (sin t / t) • v = u := by
    unfold v
    rw [hs, smul_smul, div_mul_div_cancel₀ ht.ne', div_self pos.ne', one_smul]
  refine ⟨v, by unfold v; rw [real_inner_smul_right, hu, mul_zero], ?_, ?_⟩
  · rw [norm_neg, hv, if_neg ht.ne', hc, smul_neg, ec]
    unfold u
    abel
  · dsimp only
    rw [hv, if_neg ht.ne', hc, ec]
    have z : q • b + u = (2*q) • b - a := by unfold u; module
    rw [z]
    exact ⟨rfl, hn, he⟩

end OMA.Sphere

open OMA.Sphere

theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨fun p hp => ⟨smooth hp, ?_⟩, fun _ b v hb hv => great b v hb hv,
    fun _ a b ha hb hi => extrapolate a b ha hb hi⟩
  intro n x h
  refine ⟨gradient hp n x, ?_⟩
  simp only [power hp, ← Finset.mul_sum, h, mul_one]
