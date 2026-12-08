import OMAStatements.S_mo_126994

/-!
Credit: @manolosake
MathOverflow 126994, comment 333209, shows the proposed pullback
formula need not be additive. Here we rule out *every* adjoint on either
side of one and the same map. The example has both a missing output
and a two-point fiber. PR #185601 treats a different formal statement.
-/

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_126994.main := by
  intro h
  let f : Bool → Bool := fun _ => false
  have hf : Measurable f := measurable_const
  rcases h Bool Bool f hf with ⟨L, hL⟩ | ⟨R, hR⟩
  · -- The unit would put positive mass outside the range.
    have hu := Measure.le_iff.mp (hL.le_u_l (Measure.dirac true))
      {true} (measurableSet_singleton _)
    rw [Measure.map_apply hf (measurableSet_singleton _)] at hu
    have e : f ⁻¹' {true} = ∅ := by ext; simp [f]
    simp [e] at hu
  · -- The counit bounds the total mass of a simultaneous upper bound for two Diracs.
    let μ := R (Measure.dirac false)
    have hl (b : Bool) : Measure.dirac b ≤ μ := by
      apply (hR _ _).mp
      simp [f]
    have hlo (b : Bool) : 1 ≤ μ {b} := by
      simpa using Measure.le_iff.mp (hl b) {b} (measurableSet_singleton _)
    have hu := Measure.le_iff.mp (hR.l_u_le (Measure.dirac false)) univ MeasurableSet.univ
    rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.dirac_apply_of_mem (mem_univ false)] at hu
    have htwo : (1 : ENNReal) + 1 ≤ 1 := calc
      1 + 1 ≤ μ {false} + μ {true} := add_le_add (hlo false) (hlo true)
      _ = μ ({false} ∪ {true}) := (measure_union (by simp) (measurableSet_singleton _)).symm
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ ≤ 1 := hu
    norm_num at htwo
