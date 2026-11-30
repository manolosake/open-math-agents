import Mathlib

/-! # Parity of bounded-displacement derangements -/
namespace BandwidthParityGeneral
open Finset Matrix
abbrev F := ZMod 2

/-- Derangements with every displacement bounded by the positive bandwidth w. -/
noncomputable def count (w n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ∀ i : Fin n, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ w).card

variable (w : ℕ)

/-- The band matrix whose permanent is the number of bounded derangements. -/
def band (n : ℕ) : Matrix (Fin n) (Fin n) F := fun i j =>
  if i ≠ j ∧ Nat.dist i.val j.val ≤ w then 1 else 0

theorem count_det (n : ℕ) : (count w n : F) = (band w n).det := by
  classical
  rw [Matrix.det_apply']
  have sig (σ : Equiv.Perm (Fin n)) : (((Equiv.Perm.sign σ : ℤ) : F)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq <;> rw [eq] <;> decide
  simp_rw [sig,one_mul]
  simp only [band, Fintype.prod_boole]
  let p := fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ≠ i ∧ Nat.dist (σ i).val i.val ≤ w
  calc
    _ = ∑ σ, if p σ then (1:F) else 0 := Finset.natCast_card_filter p univ
    _ = _ := by
      apply sum_congr rfl
      intro σ _
      by_cases h : p σ
      · simp only [h,if_true]
        simp only [p] at h
        simp [h]
      · simp only [h,if_false]
        simp only [p] at h
        simp [h]

/-- Extend the vector by ten zero entries on the left and an infinite zero tail. -/
def pad {n : ℕ} (v : Fin n → F) (t : ℕ) : F :=
  if h : w ≤ t ∧ t < n + w then v ⟨t-w, by omega⟩ else 0

@[simp] theorem pad_inside {n : ℕ} (v : Fin n → F) (i : Fin n) :
    pad w v (w+i.val) = v i := by
  simp [pad,show w+i.val<n+w by have := i.isLt; omega]

theorem pad_left {n : ℕ} (v : Fin n → F) {t : ℕ} (h : t < w) : pad w v t = 0 := by
  simp [pad,show ¬w≤t by omega]

theorem pad_right {n : ℕ} (v : Fin n → F) {t : ℕ} (h : n+w ≤ t) : pad w v t = 0 := by
  simp [pad,show ¬t<n+w by omega]

/-- The sum at offsets 0..20, with the central position omitted. -/
def window (x : ℕ → F) (t : ℕ) : F :=
  ∑ k : Fin (2*w+1), if k.val = w then 0 else x (t+k.val)

/-- A padded coordinate can equivalently be evaluated by testing all actual columns. -/
theorem pad_sum {n : ℕ} (v : Fin n → F) (t : ℕ) :
    pad w v t = ∑ j : Fin n, if w+j.val=t then v j else 0 := by
  classical
  by_cases inside : w ≤ t ∧ t<n+w
  · let j : Fin n := ⟨t-w, by omega⟩
    have eq : w+j.val=t := by dsimp [j]; omega
    rw [←eq,pad_inside w]
    simp [Fin.val_inj]
  · rw [Finset.sum_eq_zero]
    · simp [pad,inside]
    · intro j _
      have := j.isLt
      simp [show w+j.val≠t by omega]

theorem omit_sum {α : Type*} [Fintype α] (b : Prop) [Decidable b] (f : α → F) :
    (if b then 0 else ∑ j, f j) = ∑ j, if b then 0 else f j := by
  by_cases h : b <;> simp [h]

/-- Row i of the original matrix sees exactly the noncentral entries of the padded window. -/
theorem window_eq {n : ℕ} (v : Fin n → F) (i : Fin n) :
    window w (pad w v) i.val = (band w n *ᵥ v) i := by
  classical
  unfold window
  simp_rw [pad_sum w, omit_sum]
  rw [Finset.sum_comm]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  by_cases ij : i ≠ j ∧ Nat.dist i.val j.val ≤ w
  · have hv : i.val ≠ j.val := fun e => ij.1 (Fin.ext e)
    have dist := ij.2
    unfold Nat.dist at dist
    let k : Fin (2*w+1) := ⟨w+j.val-i.val, by omega⟩
    have key : k.val ≠ w ∧ w+j.val=i.val+k.val := by dsimp [k]; omega
    rw [Finset.sum_eq_single k]
    · simp [band,ij,key]
    · intro l _ hl
      have ne : w+j.val≠i.val+l.val := fun e => hl (Fin.ext (by omega))
      simp [ne]
    · simp
  · have none (l : Fin (2*w+1)) (h : l.val ≠ w) : w+j.val ≠ i.val+l.val := by
      intro e
      apply ij
      constructor
      · intro q; subst j; omega
      · unfold Nat.dist; have := l.isLt; omega
    rw [Finset.sum_eq_zero]
    · simp [band,ij]
    · intro l _
      by_cases h : l.val=w <;> simp [h,none l]

end BandwidthParityGeneral
