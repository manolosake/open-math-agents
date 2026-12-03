import OMAStatements.S_mo_381292
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace GammaAnswers

private theorem integrate_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r = ∫ x, gammaPDFReal a r x * f x := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_gammaPDFReal a r).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)]

theorem gamma_nonnegative (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  unfold gammaMeasure
  apply (ae_withDensity_iff (measurable_gammaPDFReal a r).ennreal_ofReal).mpr
  exact ae_of_all _ fun x hx => le_of_not_gt fun h => hx (gammaPDF_of_neg h)

theorem gamma_laplace {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ∫ x : ℝ, Real.exp (-(k * x)) ∂gammaMeasure a b⁻¹ = (1 + b * k) ^ (-a) := by
  let r := b⁻¹
  have hr : 0 < r := inv_pos.mpr hb
  have hrk : 0 < r + k := add_pos_of_pos_of_nonneg hr (Nat.cast_nonneg k)
  have hc : (r / (r + k)) ^ a = (1 + b * k) ^ (-a) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1
    dsimp [r]
    field_simp
  let := isProbabilityMeasure_gammaMeasure ha hrk
  have hd (x : ℝ) : gammaPDFReal a r x * Real.exp (-(k*x)) =
      (r/(r+k))^a * gammaPDFReal a (r+k) x := by
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal, if_pos hx, Real.div_rpow hr.le hrk.le]
      rw [show -((r + k)*x) = -(r*x) + -(k*x) by ring, Real.exp_add]
      have hn := (Real.rpow_pos_of_pos hrk a).ne'
      field_simp
    · simp [gammaPDFReal, hx]
  have hone : (∫ x : ℝ, gammaPDFReal a (r + k) x) = 1 := by
    simpa using (integrate_gamma ha hrk (fun _ => (1 : ℝ))).symm
  change (∫ x : ℝ, Real.exp (-(k*x)) ∂gammaMeasure a r) = _
  rw [integrate_gamma ha hr, integral_congr_ae (ae_of_all _ hd), integral_const_mul, hone, mul_one, hc]

noncomputable def zValue {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.exp (-(∑ i, x i))

theorem gamma_z_in_unit {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) :
    ∀ᵐ x ∂Measure.pi (fun i => gammaMeasure (a i) (b i)⁻¹), zValue x ∈ Icc 0 1 := by
  let μ := fun i => gammaMeasure (a i) (b i)⁻¹
  let (i : Fin n) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  have hall : ∀ᵐ x ∂Measure.pi μ, ∀ i, 0 ≤ x i := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (gamma_nonnegative _ _)
  filter_upwards [hall] with x hx
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hx i))⟩

theorem gamma_z_moment {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (k : ℕ) :
    ∫ x, (zValue x)^k ∂Measure.pi (fun i => gammaMeasure (a i) (b i)⁻¹) =
      ∏ i, (1 + b i * k) ^ (-(a i)) := by
  let μ := fun i => gammaMeasure (a i) (b i)⁻¹
  let (i : Fin n) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  have he (x : Fin n → ℝ) : (zValue x)^k = ∏ i, Real.exp (-(k*x i)) := by
    rw [zValue, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    simp [Finset.mul_sum]
  change (∫ x, (zValue x)^k ∂Measure.pi μ) = _
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (μ := μ) (fun (_ : Fin n) (v : ℝ) => Real.exp (-(k * v)))]
  exact Finset.prod_congr rfl (fun i _ => gamma_laplace (ha i) (hb i) k)

end GammaAnswers


open Filter Set MeasureTheory
open scoped Topology unitInterval BigOperators

namespace GammaAnswers

open OMA.S_mo_381292

private theorem factor_cont {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => if z = 0 then 0 else (b - Real.log z) ^ (-a)) (Icc 0 1) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases h : z = 0
  · subst z
    rw [continuousAt_iff_punctured_nhds]
    rw [if_pos rfl]
    have ht : Tendsto (fun t : ℝ => b - Real.log t) (𝓝[≠] 0) atTop := by
      apply tendsto_atTop.mpr
      intro C
      filter_upwards [tendsto_atBot.mp Real.tendsto_log_nhdsNE_zero (b-C)] with t ht
      linarith
    apply ((tendsto_rpow_neg_atTop ha).comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [show t ≠ 0 from ht]
  · have hp : 0 < b - Real.log z := by
      have := Real.log_nonpos hz.1 hz.2
      linarith
    have hc := (continuousAt_const.sub (Real.continuousAt_log h)).rpow_const (p := -a) (Or.inl hp.ne')
    apply hc.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with t ht
    simp [ht]

theorem transformed_cont {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ContinuousOn (transformed a b) (Icc 0 1) :=
  continuousOn_finsetProd Finset.univ (fun j _ => factor_cont (ha j) (hb j))

theorem transformed_mono {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    MonotoneOn (transformed a b) (Icc 0 1) := by
  intro u hu v hv huv
  have pos (j : Fin m) (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : 0 < b j - Real.log z :=
    sub_pos.mpr (lt_of_le_of_lt (Real.log_nonpos hz.1 hz.2) (hb j))
  unfold transformed
  apply Finset.prod_le_prod
  · intro j _
    split <;> first | exact le_rfl | exact Real.rpow_nonneg (pos j u hu).le _
  · intro j _
    by_cases h : u = 0
    · rw [if_pos h]
      by_cases hvz : v = 0
      · rw [if_pos hvz]
      · rw [if_neg hvz]
        exact Real.rpow_nonneg (pos j v hv).le _
    · have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h)
      have hv0 := hu0.trans_le huv
      simp only [if_neg h, if_neg hv0.ne']
      exact Real.rpow_le_rpow_of_nonpos (pos j v hv)
        (sub_le_sub_left (Real.log_le_log hu0 huv) _) (neg_nonpos.mpr (ha j).le)

noncomputable def transformedMap {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) : C(I, ℝ) :=
  ⟨fun z => transformed a b z, continuousOn_iff_continuous_domRestrict.mp (transformed_cont a b ha hb)⟩

theorem eval_bernstein {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) (N : ℕ) (x : I) :
    (approximationPoly a b N).eval (x:ℝ) = bernsteinApproximation N (transformedMap a b ha hb) x := by
  unfold approximationPoly
  rw [Polynomial.eval_finsetSum, bernsteinApproximation.apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]
  change transformed a b ((j:ℝ)/N) * (bernsteinPolynomial ℝ N j).eval (x:ℝ) =
    (bernsteinPolynomial ℝ N j).eval (x:ℝ) * transformed a b ((j:ℝ)/N)
  exact mul_comm _ _

theorem poly_bounds (p : Polynomial ℝ) {u t v : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (htv : t ≤ v) :
    polyLo p u v ≤ p.eval t ∧ p.eval t ≤ polyHi p u v := by
  rw [Polynomial.eval_eq_sum]
  unfold polyLo polyHi Polynomial.sum
  have bounds (k : ℕ) (c : ℝ) : min (c*u^k) (c*v^k) ≤ c*t^k ∧ c*t^k ≤ max (c*u^k) (c*v^k) := by
    have h1 : u^k ≤ t^k := pow_le_pow_left₀ hu hut k
    have h2 : t^k ≤ v^k := pow_le_pow_left₀ (hu.trans hut) htv k
    rcases le_total 0 c with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 h),
        (mul_le_mul_of_nonneg_left h2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 h),
        (mul_le_mul_of_nonpos_left h1 h).trans (le_max_left _ _)⟩
  exact ⟨Finset.sum_le_sum fun k _ => (bounds k _).1, Finset.sum_le_sum fun k _ => (bounds k _).2⟩

private theorem unit_mesh {K : ℕ} (hK : 0 < K) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ j : Fin K, (j : ℝ) / K ≤ t ∧ t ≤ ((j : ℝ) + 1) / K := by
  have kpos : 0 < (K : ℝ) := by exact_mod_cast hK
  by_cases ht1 : t = 1
  · subst t
    refine ⟨⟨K-1, by omega⟩, ?_, ?_⟩
    · rw [div_le_iff₀ kpos, one_mul]; exact_mod_cast Nat.sub_le K 1
    · rw [le_div_iff₀ kpos, one_mul]; change (K : ℝ) ≤ ((K-1 : ℕ) : ℝ) + 1
      exact_mod_cast (show K ≤ (K-1)+1 by omega)
  · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have hprod : t*K < K := by linarith [mul_lt_mul_of_pos_right hlt kpos]
    have hf : ⌊t*K⌋₊ < K := (Nat.floor_lt (mul_nonneg ht.1 kpos.le)).mpr hprod
    refine ⟨⟨_, hf⟩, (div_le_iff₀ kpos).mpr (Nat.floor_le (mul_nonneg ht.1 kpos.le)), ?_⟩
    exact (le_div_iff₀ kpos).mpr (Nat.lt_floor_add_one (t*K)).le

theorem certified_pointwise {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j)
    (hb : ∀ j, 0 < b j) {N K : ℕ} {e : ℝ} (hc : certified a b N K e)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    |(approximationPoly a b N).eval t - transformed a b t| ≤ e := by
  rcases hc with ⟨hK,hc⟩
  obtain ⟨j, hj, hj'⟩ := unit_mesh hK ht
  let u : ℝ := (j : ℝ) / K
  let v : ℝ := ((j : ℝ)+1) / K
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : v ≤ 1 := by
    dsimp [v]; rw [div_le_iff₀ hk, one_mul]
    exact_mod_cast j.isLt
  have hmono := transformed_mono a b ha hb
  have h1 := hmono (show u ∈ Icc 0 1 from ⟨hu, hj.trans ht.2⟩) ht hj
  have h2 := hmono ht (show v ∈ Icc 0 1 from ⟨ht.1.trans hj',hv⟩) hj'
  have hh := poly_bounds (approximationPoly a b N) hu hj hj'
  have cc : polyHi (approximationPoly a b N) u v - transformed a b u ≤ e ∧
    transformed a b v - polyLo (approximationPoly a b N) u v ≤ e := hc j
  exact abs_le.mpr ⟨by linarith [hh.1, cc.2], by linarith [hh.2,cc.1]⟩

end GammaAnswers

namespace GammaAnswers

open OMA.S_mo_381292
open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology unitInterval BigOperators

private theorem continuous_zValue {n : ℕ} : Continuous (zValue (n := n)) := by
  unfold zValue
  fun_prop

private theorem polynomial_expectation {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (p : Polynomial ℝ) :
    (∫ x, p.eval (zValue x) ∂Measure.pi (fun i => gammaMeasure (a i) (b i)⁻¹)) =
      p.sum (fun k c => c * ∏ i, (1 + b i * (k : ℝ)) ^ (-a i)) := by
  let μ := fun i => gammaMeasure (a i) (b i)⁻¹
  let (i : Fin n) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_gammaMeasure (ha i) (inv_pos.mpr (hb i))
  have hk (k : ℕ) : Integrable (fun x : Fin n → ℝ => (zValue x)^k) (Measure.pi μ) := by
    apply Integrable.of_bound ((continuous_zValue.pow k).aestronglyMeasurable) 1
    filter_upwards [gamma_z_in_unit a b ha hb] with x hx
    change ‖zValue x ^ k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 k)]
    exact pow_le_one₀ hx.1 hx.2
  change (∫ x, p.eval (zValue x) ∂Measure.pi μ) = _
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum]
  rw [integral_finsetSum _ (fun k _ => (hk k).const_mul (p.coeff k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, gamma_z_moment a b ha hb]

private theorem expectation_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → I) (hZ : Measurable Z)
    (f g : C(I, ℝ)) (e : ℝ) (h : ∀ t, |f t - g t| ≤ e) :
    |(∫ x, f (Z x) ∂μ) - ∫ x, g (Z x) ∂μ| ≤ e := by
  have hi (k : C(I,ℝ)) : Integrable (fun x => k (Z x)) μ :=
    Integrable.of_bound (k.continuous.measurable.comp hZ).aestronglyMeasurable ‖k‖
      (ae_of_all _ (fun x => k.norm_coe_le_norm (Z x)))
  rw [← integral_sub (hi f) (hi g), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Ω, e ∂μ := norm_integral_le_of_norm_le (integrable_const e)
      (ae_of_all _ fun x => (Real.norm_eq_abs _).symm ▸ h (Z x))
    _ = e := by simp

private theorem continuous_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → I) (hZ : Measurable Z) :
    Continuous (fun f : C(I,ℝ) => ∫ x, f (Z x) ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply expectation_bound μ Z hZ f g
  intro t
  simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using (f-g).norm_coe_le_norm t

end GammaAnswers

open Filter Set MeasureTheory ProbabilityTheory GammaAnswers OMA.S_mo_381292
open scoped Topology unitInterval BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ
  let μ := fun i => gammaMeasure (α i) (β i)⁻¹
  let (i : Fin n) : IsProbabilityMeasure (μ i) := isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  let P := Measure.pi μ
  let F := transformedMap a b ha hb
  let Z : (Fin n → ℝ) → I := fun x => projIcc (0 : ℝ) 1 zero_le_one (zValue x)
  have hZ : Measurable Z := (continuous_projIcc.comp continuous_zValue).measurable
  let T := fun f : C(I,ℝ) => ∫ x, f (Z x) ∂P
  have hP (N : ℕ) : approximation a b α β N = T (bernsteinApproximation N F) := by
    rw [approximation, ← polynomial_expectation α β hα hβ]
    apply integral_congr_ae
    filter_upwards [gamma_z_in_unit α β hα hβ] with x hx
    have hZx : Z x = ⟨zValue x,hx⟩ := projIcc_of_mem _ hx
    rw [hZx]
    exact eval_bernstein a b ha hb N ⟨zValue x,hx⟩
  have hE : T F = ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂P := by
    apply integral_congr_ae
    filter_upwards [gamma_z_in_unit α β hα hβ] with x hx
    have hZx : Z x = ⟨zValue x,hx⟩ := projIcc_of_mem _ hx
    rw [hZx]
    change transformed a b (Real.exp (-(∑ i, x i))) = _
    simp [transformed, Real.exp_ne_zero, sub_neg_eq_add]
  change Tendsto (approximation a b α β) atTop (𝓝 _) ∧ _
  constructor
  · have h := (continuous_expectation P Z hZ).continuousAt.tendsto.comp (bernsteinApproximation_uniform F)
    change Tendsto (fun N => T (bernsteinApproximation N F)) atTop (𝓝 (T F)) at h
    rw [hE] at h
    exact h.congr (fun N => (hP N).symm)
  · intro N K e he
    rw [hP, ← hE]
    apply expectation_bound P Z hZ (bernsteinApproximation N F) F e
    intro t
    rw [← eval_bernstein a b ha hb N t]
    exact certified_pointwise a b ha hb he t.property
