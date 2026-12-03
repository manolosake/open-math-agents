import OMAStatements.S_mo_457020

open Filter Set Asymptotics MeasureTheory
open scoped Topology Interval

/-- The reciprocal-distance singularity survives every one of the radial weights. -/
theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1) _ (by norm_num) (by simp)
  let g : ℝ → ℝ := fun x => -x^(2*k+1)/(1+x)
  have cg : ContinuousAt g 1 := by dsimp [g]; fun_prop (disch := norm_num)
  have hg : g 1 = -(1/2) := by norm_num [g]
  apply isBigO_of_div_tendsto_nhds_of_ne_zero (a := (-(1/2):ℝ)) _ (by norm_num)
  have gt : Tendsto g (𝓝[≠] (1:ℝ)) (𝓝 (-(1/2):ℝ)) := by
    rw [← hg]
    exact cg.tendsto.mono_left nhdsWithin_le_nhds
  apply gt.congr'
  have positive : ∀ᶠ x : ℝ in 𝓝[≠] (1:ℝ), 0 < x :=
    (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [positive, self_mem_nhdsWithin] with x hx hne
  have hx1 : x ≠ 1 := hne
  have den : 1-x^2 ≠ 0 := by
    intro hz
    rcases mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith) with h | h
    · exact hx1 (sub_eq_zero.mp h)
    · linarith
  change -(x^(2*k+1))/(1+x) = (x^(2*k+1)/(1-x^2)) / (x-1)⁻¹
  have posDen : 1+x ≠ 0 := by linarith
  field_simp [sub_ne_zero.mpr hx1, den, posDen]
  ring
