import OMAStatements.S_mo_406914

open Set Metric

/-- The function is constant inside the disk by the open mapping theorem.
Continuity gives the same value at each boundary point. -/
theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f continuous holomorphic realImage
  have analytic := holomorphic.analyticOnNhd isOpen_ball
  have connected : IsConnected (ball (0:ℂ) 1) := isConnected_ball (by norm_num)
  obtain ⟨c,hc⟩ := analytic.eq_const_of_im_eq_const
    (fun z hz => realImage z (ball_subset_closedBall hz)) isOpen_ball connected
  have interior : EqOn f (fun _ => c) (ball 0 1) := hc
  have cl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball (0:ℂ) (by norm_num)
  refine ⟨c, ?_⟩
  change EqOn f (fun _ => c) (closedBall 0 1)
  exact interior.of_subset_closure continuous continuousOn_const ball_subset_closedBall (by rw [cl])
