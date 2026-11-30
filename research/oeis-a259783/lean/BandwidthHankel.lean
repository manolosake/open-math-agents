import Mathlib
namespace BandwidthHankel

/-- Invertibility of the shifted moment matrix gives a finite witness against each lower-order recurrence. -/
theorem finite_obstruction {K : Type*} [Field K] {d : ℕ} (s : ℕ → K)
    (unit : (Matrix.of (fun i j : Fin d => s (i.val+1+j.val))).det ≠ 0) :
    ∀ r, r < d → ∀ t : Fin r → K, ∃ n < d, s (n+1+r) ≠ ∑ j : Fin r, t j*s (n+1+j.val) := by
  classical
  let M : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => s (i.val+1+j.val)
  have li : LinearIndependent K M.col := Matrix.linearIndependent_cols_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr unit))
  intro r short t
  by_contra! agreement
  let last : Fin d := ⟨r,short⟩
  let cut : Set (Fin d) := {i | i.val < r}
  let embed : Fin r → Fin d := fun j => ⟨j.val,j.isLt.trans short⟩
  have same : M.col last = ∑ j : Fin r, t j • M.col (embed j) := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact agreement i.val i.isLt
  apply (li.notMem_span_image (s:=cut) (x:=last) (by simp [cut,last]))
  rw [same]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨embed j,j.isLt,rfl⟩)

end BandwidthHankel
