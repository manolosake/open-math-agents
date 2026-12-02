import OMAReductions.R_Green36_green_36_R1_H2_R1
import Mathlib

/-! Integer-power constructions for Green 36 give the real-exponent bounds
with exactly the same finite group and sets. Credit to Oceanswave for the
integer-power reduction. -/

namespace Green36Bounds

private theorem raised (n d k : ℕ) (t : ℝ) (h : t * d = k) :
    ((n : ℝ)^t)^(d : ℝ) = (n ^ k : ℕ) := by
  rw [← Real.rpow_mul (Nat.cast_nonneg n), h, Real.rpow_natCast, Nat.cast_pow]

theorem bounds {d n h : ℕ} (hd : 1 ≤ d) (above : h^d ≤ n^(2*d+1)) :
    (h : ℝ) ≤ (n : ℝ)^(2+1/(d:ℝ)) := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have eqn : (2 + 1/(d:ℝ))*(d:ℝ) = (2*d+1 : ℕ) := by
    push_cast
    field_simp <;> ring
  apply (Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _) dp).mp
  rw [raised n d _ _ eqn, Real.rpow_natCast]
  exact_mod_cast above

theorem product_bound {d n a b : ℕ} (hd : 1 ≤ d) (below : n^(2*d-1) ≤ (a*b)^d) :
    (n : ℝ)^(2-1/(d:ℝ)) ≤ (a : ℝ)*b := by
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have eqn : (2 - 1/(d:ℝ))*(d:ℝ) = (2*d-1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*d)]
    push_cast
    field_simp <;> ring
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)) dp).mp
  rw [raised n d _ _ eqn, Real.rpow_natCast]
  exact_mod_cast below

end Green36Bounds

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro construct d N hd
  obtain ⟨n, hN, hn, H, grp, finite, A, B, above, below, property⟩ := construct d N hd
  exact ⟨n, hN, hn, H, grp, finite, A, B, Green36Bounds.bounds hd above,
         fun i => Green36Bounds.product_bound hd (below i), property⟩
