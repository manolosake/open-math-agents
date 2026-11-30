import Mathlib

namespace BandwidthRowSet
open Finset

abbrev Mask (w : ℕ) := Finset (Fin (2*w))

def boundary (w : ℕ) : Mask w := univ.filter fun i => i.val<w

/-- Translate the two-width mask into the set of already occupied integer columns. -/
def used (w t : ℕ) (s : Mask w) (z : ℤ) : Prop :=
  z<(t:ℤ)-w ∨ ∃ i∈s, z=(t:ℤ)-w+i.val

def column (w t : ℕ) (k : Fin (2*w+1)) : ℤ := (t:ℤ)-w+k.val

def legal (w : ℕ) (s u : Mask w) (k : Fin (2*w+1)) : Prop :=
  k.val≠w ∧ (∀ i∈s, i.val≠k.val) ∧ (k.val=0 ∨ ∃ i∈s,i.val=0) ∧
    ∀ j, j∈u ↔ j.val+1=k.val ∨ ∃ i∈s,i.val=j.val+1

theorem boundary_used (w t : ℕ) (z : ℤ) : used w t (boundary w) z ↔ z<t := by
  constructor
  · rintro (h|⟨i,hi,e⟩)
    · omega
    · have h : i.val<w := (mem_filter.mp hi).2
      omega
  · intro h
    by_cases old : z<(t:ℤ)-w
    · exact Or.inl old
    · let m := (z-t+w).toNat
      have he : (m:ℤ)=z-t+w := Int.toNat_of_nonneg (by omega)
      have ml : m<w := by omega
      let i : Fin (2*w) := ⟨m,by omega⟩
      exact Or.inr ⟨i,mem_filter.mpr ⟨mem_univ _,ml⟩,by change z=(t:ℤ)-w+m; omega⟩

theorem free_column {w t : ℕ} {s u : Mask w} {k : Fin (2*w+1)} (h : legal w s u k) :
    ¬used w t s (column w t k) := by
  unfold column
  rintro (neg|⟨i,hi,e⟩)
  · omega
  · exact h.2.1 i hi (by omega)

theorem updated {w t : ℕ} {s u : Mask w} {k : Fin (2*w+1)} (h : legal w s u k) (z : ℤ) :
    used w (t+1) u z ↔ z=column w t k ∨ used w t s z := by
  obtain ⟨_,free,first,rule⟩ := h
  unfold used column
  push_cast
  constructor
  · rintro (low|⟨j,hj,eq⟩)
    · by_cases older : z<(t:ℤ)-w
      · exact Or.inr (Or.inl older)
      · rcases first with chosen|⟨i,mem,zero⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inr ⟨i,mem,by omega⟩)
    · rcases (rule j).mp hj with chosen|⟨i,mem,shift⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨i,mem,by omega⟩)
  · rintro (chosen|low|⟨i,mem,old⟩)
    · by_cases zero : k.val=0
      · exact Or.inl (by omega)
      · let j : Fin (2*w) := ⟨k.val-1,by have := k.isLt; omega⟩
        have val : j.val+1=k.val := by change k.val-1+1=k.val; omega
        exact Or.inr ⟨j,(rule j).mpr (Or.inl val),by omega⟩
    · exact Or.inl (by omega)
    · by_cases zero : i.val=0
      · exact Or.inl (by omega)
      · let j : Fin (2*w) := ⟨i.val-1,by have := i.isLt; omega⟩
        have val : j.val+1=i.val := by change i.val-1+1=i.val; omega
        exact Or.inr ⟨j,(rule j).mpr (Or.inr ⟨i,mem,val.symm⟩),by omega⟩

theorem read_slot (w t : ℕ) (s : Mask w) (i : Fin (2*w)) :
    used w t s ((t:ℤ)-w+i.val) ↔ i∈s := by
  constructor
  · rintro (h|⟨j,hj,e⟩)
    · omega
    · exact (show j=i by apply Fin.ext; omega) ▸ hj
  · intro h
    exact Or.inr ⟨i,h,rfl⟩

end BandwidthRowSet
