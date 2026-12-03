import OMAStatements.S_mo_330387

open Set MeasureTheory intervalIntegral

/-- At the threshold the two one-sided derivatives are one and zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  let F (t : ℝ) := ∫ s in (0:ℝ)..t, (Iic (1:ℝ)).indicator (fun _ : ℝ => (1:ℝ)) s
  have low (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t = t := by
    calc
      F t = ∫ _ in (0:ℝ)..t, (1:ℝ) := by
        apply integral_congr
        intro s hs
        have hst : s ≤ t := ((uIcc_of_le ht.1) ▸ hs).2
        exact indicator_of_mem (hst.trans ht.2 : s ∈ Iic 1) (fun _ : ℝ => (1:ℝ))
      _ = t := by simp
  have high (t : ℝ) (ht : 1 ≤ t) : F t = 1 := by
    have cut : (1:ℝ) ∈ Icc 0 t := ⟨zero_le_one,ht⟩
    change (∫ s in (0:ℝ)..t, indicator {s : ℝ | s ≤ 1} (fun _ : ℝ => (1:ℝ)) s) = 1
    rw [intervalIntegral.integral_indicator cut]
    norm_num
  refine ⟨low, high, ?_⟩
  change ¬DifferentiableAt ℝ F 1
  intro df
  have at1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have left : HasDerivWithinAt F 1 (Icc 0 1) 1 :=
    (hasDerivAt_id (1:ℝ)).hasDerivWithinAt.congr_of_mem low at1
  have right : HasDerivWithinAt F 0 (Ici 1) 1 :=
    (hasDerivAt_const (1:ℝ) (1:ℝ)).hasDerivWithinAt.congr_of_mem high (by simp)
  have dl := df.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 1 at1)
  have dr := df.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (1:ℝ))
  rw [left.derivWithin (uniqueDiffOn_Icc_zero_one 1 at1)] at dl
  rw [right.derivWithin (uniqueDiffWithinAt_Ici (1:ℝ))] at dr
  linarith
