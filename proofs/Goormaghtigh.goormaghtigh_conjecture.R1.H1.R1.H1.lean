import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

/-! The algebraic implication in @Oceanswave's reduction of the odd-length case.
The classification of solutions of the power equation is the hypothesis. -/

open Goormaghtigh

private theorem repunit_three_explicit (x : ℕ) : repunit x 3 = x ^ 2 + x + 1 := by
  simp [repunit, Finset.sum_range_succ] <;> ring

private theorem repunit_length_strict {y : ℕ} (hy : 0 < y) : StrictMono (repunit y) := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp only [repunit, Finset.sum_range_succ]
  exact Nat.lt_add_of_pos_right (pow_pos hy j)

private theorem repunit_three_base_strict : StrictMono (fun x => repunit x 3) := by
  intro x y hxy
  simp only [repunit_three_explicit]
  have hs := Nat.pow_le_pow_left hxy.le 2
  omega

theorem OMA.solution : OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1.H1 := by
  intro classify x y n hx hy hxy hn hodd heq
  have hne : n ≠ 3 := by
    rintro rfl
    exact hxy (repunit_three_base_strict.injective heq)
  have hlength : repunit y 3 < repunit y n :=
    repunit_length_strict (by omega : 0 < y) (by omega : 3 < n)
  have hyx : y < x := by
    by_contra! h
    have hbase := repunit_three_base_strict.monotone h
    omega
  obtain ⟨j, hj⟩ := hodd
  have hlen : 2 * (j - 2) + 5 = n := by omega
  have hg : repunit y n * (y - 1) + 1 = y ^ n := by
    simpa only [repunit, Nat.sub_add_cancel (by omega : 1 ≤ y)] using geom_sum_mul_add (y - 1) n
  have hpower : (x ^ 2 + x + 1) * (y - 1) + 1 = y ^ (2 * (j - 2) + 5) := by
    rw [← repunit_three_explicit, heq, hlen]
    exact hg
  rcases classify x y (j - 2) hy hyx hpower with rfl | rfl
  · left; norm_num [repunit_three_explicit]
  · right; norm_num [repunit_three_explicit]
