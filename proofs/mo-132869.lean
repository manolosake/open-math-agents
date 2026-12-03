import OMAStatements.S_mo_132869

/-- Comparison with the harmonic and inverse-square series, respectively. -/
theorem OMA.solution : type_of% @OMA.S_mo_132869.main := by
  have piLower : 1 ≤ Real.pi := Real.pi_gt_three.le.trans' (by norm_num)
  constructor
  · intro hs
    apply Real.not_summable_one_div_natCast
    apply Summable.of_nonneg_of_le (fun n : ℕ => by positivity) _ (hs.mul_left (1+Real.pi))
    intro n
    by_cases hn : n = 0
    · simp [hn]; positivity
    · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have pos : 0 < (n:ℝ) := by positivity
      have hx : 0 < Real.sqrt (1+(Real.pi*(n:ℝ))^2) := by positivity
      have sq : Real.sqrt (1+(Real.pi*(n:ℝ))^2) ≤ (1+Real.pi)*(n:ℝ) := by
        apply (Real.sqrt_le_iff).2
        constructor
        · positivity
        · nlinarith [sq_nonneg ((n:ℝ)-1), mul_nonneg Real.pi_pos.le (sq_nonneg (n:ℝ)),
            show 1 ≤ (n:ℝ)^2 by nlinarith]
      rw [mul_one_div]
      apply (div_le_div_iff₀ pos hx).2
      linarith

  · rw [← summable_nat_add_iff 1]
    have upper : Summable (fun n : ℕ => 1 / (((n+1:ℕ):ℝ)^2)) :=
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).2
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply Summable.of_nonneg_of_le (fun n : ℕ => by positivity) _ upper
    intro n
    apply one_div_le_one_div_of_le (by positivity)
    have v : 0 ≤ ((n+1:ℕ):ℝ) := by positivity
    have m : ((n+1:ℕ):ℝ) ≤ Real.pi*((n+1:ℕ):ℝ) := le_mul_of_one_le_left v piLower
    have q := pow_le_pow_left₀ v m 2
    linarith
