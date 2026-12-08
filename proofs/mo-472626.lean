import OMAStatements.S_mo_472626

open Filter Topology Metric OMA.S_mo_472626

-- Circle argument suggested by Aleksei Kulikov, MathOverflow comment 1227644.
-- Approach the stated radius from above so that K may meet the limiting circle.
theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  intro a γ ρ ha hγ hρ K _ hK f g hf hg bf bg
  let D := fun z => ‖R K f z - R K g z‖ * weight a γ z
  let B := wnorm a γ (fun z => R K f z - R K g z)
  have wp (z : ℂ) : 0 < weight a γ z := Real.exp_pos _
  have bd : BddAbove (Set.range D) := by
    obtain ⟨u, hu⟩ := bf
    obtain ⟨v, hv⟩ := bg
    refine ⟨max 0 (u + v), ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ K
    · simp [D, R, hz]
    · apply le_max_of_le_right
      simp only [D, R, Set.indicator_of_mem (Set.mem_compl hz)]
      refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (wp z).le).trans ?_
      rw [add_mul]
      exact add_le_add (hu (Set.mem_range_self z)) (hv (Set.mem_range_self z))
  have hB (z : ℂ) : D z ≤ B := le_ciSup bd z
  have ext (z : ℂ) (hz : z ∉ K) : ‖f z - g z‖ * weight a γ z ≤ B := by
    simpa only [D, R, Set.indicator_of_mem (Set.mem_compl hz)] using hB z
  apply ciSup_le
  intro z
  change ‖f z - g z‖ * weight a γ z ≤ Real.exp (a * ρ ^ γ) * B
  by_cases hz : z ∈ K
  · refine (mul_le_of_le_one_right (norm_nonneg _) (show weight a γ z ≤ 1 from
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans ?_
    have hc : Continuous (fun r : ℝ => Real.exp (a * r ^ γ) * B) :=
      (continuous_const.mul (Real.continuous_rpow_const hγ.le)).rexp.mul continuous_const
    apply ge_of_tendsto (hc.continuousWithinAt (x := ρ) (s := Set.Ioi ρ))
    filter_upwards [self_mem_nhdsWithin] with r (hr : ρ < r)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := r)) (hf.sub hg).diffContOnCl ?_
      (subset_closure (mem_ball.mpr ((mem_closedBall.mp (hK hz)).trans_lt hr)))
    intro w hw
    rw [frontier_ball _ (hρ.trans_lt hr).ne', mem_sphere, dist_zero_right] at hw
    have h := ext w (fun h => hr.not_ge (by simpa [mem_closedBall, hw] using hK h))
    rw [weight, hw, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm B] at h
    exact h
  · exact (ext z hz).trans (le_mul_of_one_le_left
      ((mul_nonneg (norm_nonneg _) (wp z).le).trans (ext z hz))
      (Real.one_le_exp_iff.mpr (by positivity)))
