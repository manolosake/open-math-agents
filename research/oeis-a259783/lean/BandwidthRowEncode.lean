import BandwidthRowTrace
import OMAStatements.S_oeis_a259783

namespace BandwidthRowSet
open Finset

private theorem legal_of_update {w t : ℕ} {s u : Mask w} {k : Fin (2*w+1)}
    (der : k.val≠w) (free : ¬used w t s (column w t k))
    (update : ∀ z,used w (t+1) u z ↔ z=column w t k ∨ used w t s z) : legal w s u k := by
  refine ⟨der,?_,?_,?_⟩
  · intro i hi same
    exact free (Or.inr ⟨i,hi,by unfold column; omega⟩)
  · have base : used w (t+1) u ((t:ℤ)-w) := Or.inl (by push_cast; omega)
    rcases (update _).mp base with eq|lo|⟨i,mem,eq⟩
    · left; unfold column at eq; omega
    · omega
    · exact Or.inr ⟨i,mem,by omega⟩
  · intro j
    rw [←read_slot w (t+1) u j,update]
    unfold used column
    push_cast
    constructor
    · rintro (eq|lo|⟨i,mem,eq⟩)
      · exact Or.inl (by omega)
      · omega
      · exact Or.inr ⟨i,mem,by omega⟩
    · rintro (eq|⟨i,mem,eq⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr ⟨i,mem,by omega⟩)

variable {w n : ℕ}

def admissible (w : ℕ) (σ : Equiv.Perm (Fin n)) :=
  ∀ i : Fin n, σ i≠i ∧ Nat.dist (σ i).val i.val≤w

def past (σ : Equiv.Perm (Fin n)) (t : ℕ) (z : ℤ) :=
  z<0 ∨ ∃ i : Fin n, i.val<t ∧ z=(σ i).val

private lemma past_low (σ : Equiv.Perm (Fin n)) (h : admissible w σ) {t : ℕ} (ht : t≤n)
    {z : ℤ} (hz : z<(t:ℤ)-w) : past σ t z := by
  by_cases neg : z<0
  · exact Or.inl neg
  · let j : Fin n := ⟨z.toNat,by omega⟩
    have val : (j.val:ℤ)=z := Int.toNat_of_nonneg (by omega)
    let i := σ.symm j
    have ij : σ i=j := σ.apply_symm_apply j
    have dist := (h i).2
    rw [ij] at dist
    unfold Nat.dist at dist
    exact Or.inr ⟨i,by omega,by rw [ij,val]⟩

private lemma past_high (σ : Equiv.Perm (Fin n)) (h : admissible w σ) {t : ℕ} {z : ℤ}
    (seen : past σ t z) : z<(t:ℤ)+w := by
  rcases seen with neg|⟨i,earlier,eq⟩
  · omega
  · have dist := (h i).2
    unfold Nat.dist at dist
    omega

noncomputable def stateOf (w : ℕ) (σ : Equiv.Perm (Fin n)) (t : ℕ) : Mask w := by
  classical exact univ.filter fun i => past σ t ((t:ℤ)-w+i.val)

theorem exact_stateOf (σ : Equiv.Perm (Fin n)) (h : admissible w σ) {t : ℕ} (ht : t≤n) (z : ℤ) :
    used w t (stateOf w σ t) z ↔ past σ t z := by
  classical
  constructor
  · rintro (lo|⟨i,mem,eq⟩)
    · exact past_low σ h ht lo
    · exact eq ▸ (mem_filter.mp mem).2
  · intro old
    by_cases lo : z<(t:ℤ)-w
    · exact Or.inl lo
    · have high := past_high σ h old
      let j : Fin (2*w) := ⟨(z-t+w).toNat,by omega⟩
      have coord : (j.val:ℤ)=z-t+w := Int.toNat_of_nonneg (by omega)
      have eq : z=(t:ℤ)-w+j.val := by omega
      exact Or.inr ⟨j,mem_filter.mpr ⟨mem_univ _,eq ▸ old⟩,eq⟩

private theorem past_after (σ : Equiv.Perm (Fin n)) (i : Fin n) (z : ℤ) :
    past σ (i.val+1) z ↔ z=(σ i).val ∨ past σ i.val z := by
  constructor
  · rintro (lo|⟨j,hj,eq⟩)
    · exact Or.inr (Or.inl lo)
    · by_cases same : j=i
      · exact Or.inl (same ▸ eq)
      · have ne : j.val≠i.val := fun e => same (Fin.ext e)
        exact Or.inr (Or.inr ⟨j,by omega,eq⟩)
  · rintro (same|lo|⟨j,hj,eq⟩)
    · exact Or.inr ⟨i,by omega,same⟩
    · exact Or.inl lo
    · exact Or.inr ⟨j,by omega,eq⟩

def choice (σ : Equiv.Perm (Fin n)) (h : admissible w σ) (i : Fin n) : Fin (2*w+1) :=
  ⟨(σ i).val+w-i.val,by have dist := (h i).2; unfold Nat.dist at dist; omega⟩

theorem choice_column (σ : Equiv.Perm (Fin n)) (h : admissible w σ) (i : Fin n) :
    column w i.val (choice σ h i)=(σ i).val := by
  have dist := (h i).2
  unfold Nat.dist at dist
  unfold column choice
  simp only
  omega

private theorem initial_state (σ : Equiv.Perm (Fin n)) (h : admissible w σ) :
    stateOf w σ 0=boundary w := by
  ext i
  rw [←read_slot w 0 (stateOf w σ 0) i,←read_slot w 0 (boundary w) i,exact_stateOf σ h (Nat.zero_le n),boundary_used]
  simp [past]

private theorem final_state (σ : Equiv.Perm (Fin n)) (h : admissible w σ) :
    stateOf w σ n=boundary w := by
  ext i
  rw [←read_slot w n (stateOf w σ n) i,←read_slot w n (boundary w) i,exact_stateOf σ h le_rfl,boundary_used]
  generalize (n:ℤ)-w+i.val=z
  constructor
  · rintro (neg|⟨j,_,eq⟩)
    · omega
    · have := (σ j).isLt; omega
  · intro lt
    by_cases neg : z<0
    · exact Or.inl neg
    · let j : Fin n := ⟨z.toNat,by omega⟩
      have eq : (j.val:ℤ)=z := Int.toNat_of_nonneg (by omega)
      exact Or.inr ⟨σ.symm j,(σ.symm j).isLt,by rw [σ.apply_symm_apply,eq]⟩

noncomputable def encode (σ : Equiv.Perm (Fin n)) (h : admissible w σ) : Closed w n where
  state t := stateOf w σ t.val
  pick := choice σ h
  start := initial_state σ h
  finish := final_state σ h
  step i := by
    apply legal_of_update (t:=i.val)
    · intro fixed
      have eq := choice_column σ h i
      unfold column at eq
      exact (h i).1 (Fin.ext (by omega))
    · simp only [Fin.val_castSucc]
      rw [choice_column,exact_stateOf σ h (Nat.le_of_lt i.isLt)]
      rintro (neg|⟨j,hj,eq⟩)
      · omega
      · have same : i=j := σ.injective (Fin.ext (by omega))
        omega
    · intro z
      change used w (i.val+1) (stateOf w σ (i.val+1)) z ↔ _
      simp only [Fin.val_castSucc]
      rw [exact_stateOf σ h i.isLt,exact_stateOf σ h (Nat.le_of_lt i.isLt),choice_column,past_after]

/-- A closed row sweep and a catalogue permutation determine each other uniquely. -/
noncomputable def equiv_perm (w n : ℕ) : Closed w n ≃ {σ : Equiv.Perm (Fin n) // admissible w σ} where
  toFun x := ⟨permutation x,permission x⟩
  invFun σ := encode σ.val σ.property
  left_inv x := by
    apply determined
    intro i
    exact (choice_column (permutation x) (permission x) i).trans (target_int x i)
  right_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply Fin.ext
    exact_mod_cast (target_int (encode σ.val σ.property) i).trans (choice_column σ.val σ.property i)

end BandwidthRowSet
