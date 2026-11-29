import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1

/-! Transfer the coordinate bound to the metric diameter of a finite planar set. -/

-- Credit: @manolosake

open scoped EuclideanGeometry

private theorem coordinate_dist (p q : ℝ²) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1.H1 := by
  rintro ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨max N 1, ?_⟩
  intro n hn A hcard hsep
  classical
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  let e : Fin n ≃ A := (Finset.equivFinOfCardEq hcard).symm
  let p (i : Fin n) : ℝ² := (e i).val
  have hp (i : Fin n) : p i ∈ A := (e i).property
  have hinj (i j : Fin n) (hij : i ≠ j) :
      (p i 0, p i 1) ≠ (p j 0, p j 1) := by
    intro h
    apply hij
    apply e.injective
    apply Subtype.ext
    change p i = p j
    ext k
    fin_cases k
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hcoord (i₁ j₁ i₂ j₂ : Fin n)
      (hd : Real.sqrt ((p i₁ 0 - p j₁ 0) ^ 2 + (p i₁ 1 - p j₁ 1) ^ 2) ≠
        Real.sqrt ((p i₂ 0 - p j₂ 0) ^ 2 + (p i₂ 1 - p j₂ 1) ^ 2)) :
      1 ≤ |Real.sqrt ((p i₁ 0 - p j₁ 0) ^ 2 + (p i₁ 1 - p j₁ 1) ^ 2) -
        Real.sqrt ((p i₂ 0 - p j₂ 0) ^ 2 + (p i₂ 1 - p j₂ 1) ^ 2)| := by
    rw [← coordinate_dist, ← coordinate_dist] at hd ⊢
    exact hsep _ _ _ _ (hp i₁) (hp j₁) (hp i₂) (hp j₂) hd
  obtain ⟨i, j, h⟩ := hN n ((le_max_left N 1).trans hn)
    (fun i => p i 0) (fun i => p i 1) hinj hcoord
  have hs : dist (p i) (p j) ^ 2 = (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq]
  rw [← hs] at h
  have hd := (sq_le_sq₀ (Nat.cast_nonneg (n-1)) dist_nonneg).mp h
  rw [Nat.cast_sub hn1, Nat.cast_one] at hd
  exact hd.trans (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hp i) (hp j))
