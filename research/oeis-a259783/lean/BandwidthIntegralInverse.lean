import BandwidthCircularStep

/-! # The row transfer for bounded derangements is invertible over every commutative ring -/

namespace BandwidthIntegralInverse
open Finset Matrix BandwidthRowSet BandwidthCircularStep

variable (R : Type*) [CommRing R]

open Classical in
noncomputable def moves {w : ℕ} (hw : 0 < w) : Matrix (Mask w) (Mask w) R :=
  fun s t => if ∃ i, eligible hw s i ∧ t = move hw s i then 1 else 0

private theorem separates {w : ℕ} {hw : 0 < w} {s t : Mask w}
    (action : ∃ i, eligible hw s i ∧ t = move hw s i) :
    zeroSlot hw ∈ s ∧ zeroSlot hw ∉ t := by
  obtain ⟨i,hi,rfl⟩ := action
  have nz : zeroSlot hw ≠ i := fun eq => hi.1 ((congrArg Fin.val eq).symm)
  exact ⟨hi.2.1,by simp [move,nz]⟩

/-- A nontrivial move removes the outgoing slot, so it cannot be followed by another
nontrivial move before the coordinate rotation. -/
theorem square_zero {w : ℕ} (hw : 0 < w) : moves R hw * moves R hw = 0 := by
  classical
  ext s t
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro u _
  by_cases first : ∃ i,eligible hw s i ∧ u = move hw s i
  · have no : ¬ ∃ i,eligible hw u i ∧ t = move hw u i :=
      fun e => (separates first).2 (separates e).1
    simp [moves,no]
  · simp [moves,first]

theorem factor {w : ℕ} (hw : 0 < w) :
    (sparse hw).map (Nat.castRingHom R) =
      (1 + moves R hw) * (Equiv.Perm.permMatrix R (rotation w).symm) := by
  classical
  rw [show (Equiv.Perm.permMatrix R (rotation w).symm) =
    ((rotation w).symm.toPEquiv.toMatrix : Matrix (Mask w) (Mask w) R) from rfl,
    PEquiv.mul_toMatrix_toPEquiv]
  ext s t
  change (Nat.castRingHom R) (if transition hw s (roll t) then 1 else 0) =
    (1 + moves R hw) s (roll t)
  by_cases e : roll t = s
  · have nomove : ¬ ∃ i,eligible hw s i ∧ s = move hw s i := by
      rintro ⟨i,hi,h⟩
      exact move_ne hi h.symm
    rw [e]
    simp [transition,moves,nomove]
  · have ne : s ≠ roll t := Ne.symm e
    by_cases m : ∃ i, eligible hw s i ∧ roll t = move hw s i <;>
      simp [Matrix.one_apply,transition,moves,e,ne,m]

/-- Integer coefficients suffice for the inverse. Its elementary factor is one minus the
same square-zero move matrix. -/
theorem transfer_unit {w : ℕ} (hw : 0 < w) : IsUnit ((sparse hw).map (Nat.castRingHom R)) := by
  classical
  rw [factor]
  let N := moves R hw
  have nil : N*N=0 := square_zero R hw
  have h : IsUnit (1+N) := by
    refine ⟨⟨1+N,1-N,?_,?_⟩,rfl⟩
    · simp [mul_sub,add_mul,nil]
    · simp [sub_mul,mul_add,nil]
  apply h.mul
  have unit := (Group.isUnit (rotation w : Equiv.Perm (Mask w))).map (Matrix.permMatrixHom (R:=R))
  exact unit

end BandwidthIntegralInverse
