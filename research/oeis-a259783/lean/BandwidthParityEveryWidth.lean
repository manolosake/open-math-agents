import BandwidthParityGeneralForms

/-! # Parity periodicity at every positive width -/

namespace BandwidthParityGeneral
open Finset Matrix
variable {w : ℕ}

def seedValue (y : Fin w → F) (j : ℕ) : F := if h : j<w then y ⟨j,h⟩ else 0

def extension (y : Fin w → F) (t : ℕ) : F := value w (seedValue y) t

theorem extend_seed (hw : 0<w) (y : Fin w → F) (i : Fin w) :
    extension y (w+i.val)=y i := by
  rw [extension,value_seed hw _ i.isLt]
  simp [seedValue,i.isLt]

def firstBlock (w : ℕ) (x : ℕ → F) (t : ℕ) : F :=
  ∑ k : Fin (2*w), if k.val=w then 0 else x (t+k.val)

theorem last_slot (hw : 0<w) (x : ℕ → F) (t : ℕ) :
    window w x t = firstBlock w x t + x (t+2*w) := by
  unfold window
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc,if_neg (show 2*w≠w by omega),firstBlock]

theorem unique_on {n : ℕ} (hw : 0<w) (x y : ℕ → F)
    (start : ∀ t, t<2*w → x t=y t)
    (hx : ∀ t, t<n → window w x t=0) (hy : ∀ t, t<n → window w y t=0) :
    ∀ u, u<n+2*w → x u=y u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu
    by_cases small : u<2*w
    · exact start u small
    let t := u-2*w
    have tu : t+2*w=u := by dsimp [t]; omega
    have tn : t<n := by omega
    have same : firstBlock w x t=firstBlock w y t := by
      apply sum_congr rfl
      intro k _
      have lt : t+k.val<u := by have := k.isLt; omega
      rw [ih _ lt (by omega)]
    have ex := hx t tn
    have ey := hy t tn
    rw [last_slot hw,tu,same] at ex
    rw [last_slot hw,tu] at ey
    exact add_left_cancel (ex.trans ey.symm)

def initialSeed (w : ℕ) {n : ℕ} (v : Fin n → F) : Fin w → F := fun i => pad w v (w+i.val)

theorem pad_ext {n : ℕ} (hw : 0<w) (v : Fin n → F) (hv : band w n *ᵥ v=0) :
    ∀ t, t<n+2*w → pad w v t=extension (initialSeed w v) t := by
  apply unique_on hw
  · intro t ht
    by_cases left : t<w
    · rw [pad_left w v left,extension,value_left w _ left]
    · let i : Fin w := ⟨t-w,by omega⟩
      have eq : w+i.val=t := by dsimp [i]; omega
      rw [←eq,extend_seed hw]
      rfl
  · intro t ht
    exact (window_eq w v ⟨t,ht⟩).trans (congrFun hv ⟨t,ht⟩)
  · intro t _; exact value_rec w _ t

def rightZero (n : ℕ) (y : Fin w → F) : Prop :=
  ∀ i : Fin w, extension y (n+w+i.val)=0

def restrictTo (n : ℕ) (y : Fin w → F) : Fin n → F := fun i => extension y (w+i.val)

theorem pad_agrees {n : ℕ} (y : Fin w → F) (hy : rightZero n y)
    (t : ℕ) (ht : t<n+2*w) : pad w (restrictTo n y) t = extension y t := by
  by_cases left : t<w
  · rw [pad_left w _ left,extension,value_left w _ left]
  by_cases mid : t<n+w
  · let j : Fin n := ⟨t-w,by omega⟩
    have eq : w+j.val=t := by dsimp [j]; omega
    rw [←eq,pad_inside]
    rfl
  · let i : Fin w := ⟨t-(n+w),by omega⟩
    have eq : n+w+i.val=t := by dsimp [i]; omega
    rw [pad_right w _ (by omega),←eq]
    exact (hy i).symm

/-- Singularity is equivalent to a nonzero seed satisfying the w right-boundary equations.
The formula for its extension uses only the residues of the position modulo w and w+1. -/
theorem singular_iff (hw : 0<w) (n : ℕ) : (band w n).det=0 ↔
    ∃ y : Fin w → F, y≠0 ∧ rightZero n y := by
  rw [←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,ne,hv⟩
    let y := initialSeed w v
    have ag := pad_ext hw v hv
    refine ⟨y,?_,?_⟩
    · intro z; apply ne; funext i
      have e := ag (w+i.val) (by have := i.isLt; omega)
      change pad w v (w+i.val)=extension y (w+i.val) at e
      rw [pad_inside,z] at e
      simpa [extension,value,potential,seedValue] using e
    · intro i
      have e := ag (n+w+i.val) (by have := i.isLt; omega)
      exact e.symm.trans (pad_right w v (by omega))
  · rintro ⟨y,ne,hy⟩
    let v := restrictTo n y
    have ag := pad_agrees y hy
    refine ⟨v,?_,?_⟩
    · intro z; apply ne; funext i
      have e := ag (w+i.val) (by have := i.isLt;omega)
      change pad w v (w+i.val)=extension y (w+i.val) at e
      rw [extend_seed hw,z] at e
      simpa [pad] using e.symm
    · funext i
      rw [←window_eq]
      change window w (pad w (restrictTo n y)) i.val=0
      rw [←value_rec w (seedValue y) i.val]
      apply sum_congr rfl
      intro k _
      exact if_congr Iff.rfl rfl (ag _ (by have := i.isLt; have := k.isLt; omega))

theorem boundary_period (n : ℕ) (y : Fin w → F) : rightZero (n+w*(w+1)) y ↔ rightZero n y := by
  have move (i : Fin w) : extension y (n+w*(w+1)+w+i.val)=extension y (n+w+i.val) := by
    rw [show n+w*(w+1)+w+i.val=(n+w+i.val)+w*(w+1) by omega]
    exact value_period w _ _
  constructor
  · intro h i; exact (move i).symm.trans (h i)
  · intro h i; exact (move i).trans (h i)

/-- The parity of the number of bounded derangements has period w(w+1) for every w>0. -/
theorem all_widths (hw : 0<w) (n : ℕ) :
    (count w (n+w*(w+1)) : F) = (count w n : F) := by
  rw [count_det,count_det]
  have zero : (band w (n+w*(w+1))).det=0 ↔ (band w n).det=0 := by
    simp only [singular_iff hw,boundary_period]
  by_cases h : (band w n).det=0
  · exact (zero.mpr h).trans h.symm
  · have one : ∀ z : F,z≠0 → z=1 := by decide
    exact (one _ (fun z => h (zero.mp z))).trans (one _ h).symm

end BandwidthParityGeneral
