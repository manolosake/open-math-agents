import OMAStatements.S_mo_250647

open intervalIntegral

/-- Evaluate the two antiderivatives before integrating in the next variable. -/
theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have inner (x : ℝ) : (∫ y in (0:ℝ)..1, (x-y)^2) = x^2-x+1/3 := by
    let F : ℝ → ℝ := fun y => (y-x)^3/3
    have d (y : ℝ) : HasDerivAt F ((x-y)^2) y := by
      dsimp [F]
      apply ((((hasDerivAt_id' y).sub_const x).pow 3).div_const 3).congr_deriv
      ring
    rw [integral_eq_sub_of_hasDerivAt (f := F) (fun y _ => d y)
      ((by fun_prop : Continuous (fun y : ℝ => (x-y)^2)).intervalIntegrable 0 1)]
    dsimp [F]; ring
  simp_rw [inner]
  let H : ℝ → ℝ := fun x => x^3/3-x^2/2+x/3
  have d (x : ℝ) : HasDerivAt H (x^2-x+1/3) x := by
    dsimp [H]
    apply (((((hasDerivAt_id' x).pow 3).div_const 3).sub
      (((hasDerivAt_id' x).pow 2).div_const 2)).add ((hasDerivAt_id' x).div_const 3)).congr_deriv
    ring
  rw [integral_eq_sub_of_hasDerivAt (f := H) (fun x _ => d x)
    ((by fun_prop : Continuous (fun x : ℝ => x^2-x+1/3)).intervalIntegrable 0 1)]
  norm_num [H]
