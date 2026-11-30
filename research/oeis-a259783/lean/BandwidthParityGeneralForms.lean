import BandwidthParityGeneralMatrix

/-! # Two periodic components solve the binary band equations at every width -/

namespace BandwidthParityGeneral
open Finset

theorem double (a : F) : a+a=0 := (by decide : ∀ z : F, z+z=0) a

/-- The additive constant in both periodic components is fixed by potential 0 = 0. -/
def potential (w : ℕ) (y : ℕ → F) (a : ℕ) : F :=
  if a=w then y 0 else ∑ k ∈ range a, y (k+1)

def value (w : ℕ) (y : ℕ → F) (t : ℕ) : F :=
  potential w y (t%w) + potential w y (t%(w+1))

theorem value_left (w : ℕ) (y : ℕ → F) {t : ℕ} (h : t<w) : value w y t=0 := by
  rw [value,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show t<w+1 by omega),double]

theorem value_seed {w : ℕ} (hw : 0<w) (y : ℕ → F) {j : ℕ} (hj : j<w) :
    value w y (w+j)=y j := by
  have left : (w+j)%w=j := by simp [Nat.mod_eq_of_lt hj]
  rw [value,left]
  cases j with
  | zero =>
    have right : (w+0)%(w+1)=w := by simp [Nat.mod_eq_of_lt]
    rw [right]
    simp [potential,show 0≠w by omega]
  | succ j =>
    have right : (w+(j+1))%(w+1)=j := by
      rw [show w+(j+1)=j+(w+1) by omega]
      simp [Nat.mod_eq_of_lt (show j<w+1 by omega)]
    rw [right]
    simp only [potential,if_neg (show j+1≠w by omega),if_neg (show j≠w by omega),sum_range_succ]
    rw [add_right_comm, double, zero_add]

theorem value_period (w : ℕ) (y : ℕ → F) (t : ℕ) :
    value w y (t+w*(w+1))=value w y t := by
  simp [value,Nat.add_mod]

def run (w : ℕ) (f : ℕ → F) (t : ℕ) : F := ∑ k ∈ range w, f (t+k)

theorem window_blocks (w : ℕ) (x : ℕ → F) (t : ℕ) :
    window w x t = run w x t + run w x (t+w+1) := by
  let f := fun k : ℕ => if k=w then (0:F) else x (t+k)
  change (∑ j : Fin (2*w+1), f j.val)=_
  rw [Fin.sum_univ_eq_sum_range f, show 2*w+1=w+(w+1) by omega, sum_range_add,
    sum_range_succ' (fun k => f (w+k))]
  have left : ∑ j ∈ range w, f j = run w x t := by
    apply sum_congr rfl
    intro j hj
    simp [f,ne_of_lt (mem_range.mp hj)]
  have right : ∑ j ∈ range w, f (w+(j+1)) = run w x (t+w+1) := by
    apply sum_congr rfl
    intro j _
    simp [f,show w+(j+1)≠w by omega,show t+(w+(j+1))=t+w+1+j by omega]
  rw [left,right]
  simp [f]

theorem run_slide (w : ℕ) (f : ℕ → F) (t : ℕ) (h : f (t+w)=f t) :
    run w f (t+1)=run w f t := by
  have a := sum_range_succ (fun k => f (t+k)) w
  have b := sum_range_succ' (fun k => f (t+k)) w
  rw [h] at a
  apply add_right_cancel (b:=f t)
  simpa only [run,Nat.add_zero,Nat.add_right_comm t 1,Nat.add_assoc,Nat.add_comm 1]
    using b.symm.trans a

/-- For any potential on w+1 vertices, the sum of its two periodic copies obeys
the twenty-slot equation at w=10 and its exact analogue at every other width. -/
theorem value_rec (w : ℕ) (y : ℕ → F) (t : ℕ) : window w (value w y) t=0 := by
  let f := fun a => potential w y (a%w)
  let g := fun a => potential w y (a%(w+1))
  have pf (a : ℕ) : f (a+w)=f a := by simp [f]
  have pg (a : ℕ) : g (a+(w+1))=g a := by simp [g]
  have addrun (a : ℕ) : run w (value w y) a=run w f a+run w g a := by
    simp [value,run,f,g,sum_add_distrib]
  have shiftedF : run w f (t+w+1)=run w f (t+1) := by
    apply sum_congr rfl
    intro k _
    change f (t+w+1+k)=f (t+1+k)
    rw [show t+w+1+k=(t+1+k)+w by omega,pf]
  have shiftedG : run w g (t+w+1)=run w g t := by
    apply sum_congr rfl
    intro k _
    change g (t+w+1+k)=g (t+k)
    rw [show t+w+1+k=(t+k)+(w+1) by omega,pg]
  rw [window_blocks,addrun,addrun,shiftedF,shiftedG,run_slide w f t (pf t),double]

end BandwidthParityGeneral
