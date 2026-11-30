import BandwidthFold

namespace BandwidthOrbits
open Finset

def crossed {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (univ.filter fun i => i.val<t).filter fun i => t ≤ (σ i).val

def internal {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  (univ.filter fun i => i.val<t).filter fun i => (σ i).val<t

lemma mem_crossed {n t : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ crossed σ t ↔ i.val<t ∧ t ≤ (σ i).val := by simp [crossed]

lemma mem_internal {n t : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ internal σ t ↔ i.val<t ∧ (σ i).val<t := by simp [internal]

lemma balance {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    (crossed σ t).card=(crossed σ.symm t).card := by
  have ii : (internal σ t).card=(internal σ.symm t).card := by
    apply card_bij (fun i _ => σ i)
    · intro i hi
      simpa [mem_internal,and_comm] using hi
    · intro _ _ _ _ h; exact σ.injective h
    · intro j hj
      refine ⟨σ.symm j,?_,by simp⟩
      simpa [mem_internal,and_comm] using hj
  have sizes (τ : Equiv.Perm (Fin n)) : (internal τ t).card+(crossed τ t).card =
      (univ.filter fun i : Fin n => i.val<t).card := by
    simpa [internal,crossed,not_lt] using
      (card_filter_add_card_filter_not (s:=univ.filter (fun i : Fin n => i.val<t)) (p:=fun i => (τ i).val<t))
  have first := sizes σ
  have second := sizes σ.symm
  omega

def Bounded {n : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, Nat.dist (σ i).val i.val ≤ w

lemma bounded_symm {n w : ℕ} {σ : Equiv.Perm (Fin n)} (hb : Bounded w σ) : Bounded w σ.symm := by
  intro i
  simpa only [Equiv.apply_symm_apply,Nat.dist_comm (σ.symm i).val i.val] using hb (σ.symm i)

lemma age_lt {n w t : ℕ} {σ : Equiv.Perm (Fin n)} (hb : Bounded w σ)
    {i : Fin n} (hi : i ∈ crossed σ t) : t-1-i.val < w := by
  obtain ⟨lo,up⟩ := mem_crossed.mp hi
  have d := hb i
  rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (lo.le.trans up)] at d
  omega

/-- Unmatched endpoints are represented only by their ages at the current cut. -/
def mask {n : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin w) :=
  univ.filter fun a => ∃ i ∈ crossed σ t, i.val + a.val + 1=t

lemma mem_mask {n w t : ℕ} {σ : Equiv.Perm (Fin n)} {a : Fin w} :
    a ∈ mask w σ t ↔ ∃ i : Fin n, i.val<t ∧ t ≤ (σ i).val ∧ i.val+a.val+1=t := by
  simp only [mask,mem_filter,mem_univ,true_and,mem_crossed]
  constructor
  · rintro ⟨i,⟨h₁,h₂⟩,h₃⟩;exact ⟨i,h₁,h₂,h₃⟩
  · rintro ⟨i,h₁,h₂,h₃⟩;exact ⟨i,⟨h₁,h₂⟩,h₃⟩

lemma mask_card {n w : ℕ} (σ : Equiv.Perm (Fin n)) (t : ℕ) (hb : Bounded w σ) :
    (mask w σ t).card = (crossed σ t).card := by
  symm
  apply card_bij (fun i hi => (⟨t-1-i.val,age_lt hb hi⟩ : Fin w))
  · intro i hi
    obtain ⟨lo,up⟩ := mem_crossed.mp hi
    exact mem_mask.mpr ⟨i,lo,up,by dsimp;omega⟩
  · intro i hi j hj a
    have d := congrArg Fin.val a
    have ilo := (mem_crossed.mp hi).1
    have jlo := (mem_crossed.mp hj).1
    apply Fin.ext
    dsimp at d
    omega
  · intro a ha
    obtain ⟨i,lo,up,ix⟩ := mem_mask.mp ha
    refine ⟨i,mem_crossed.mpr ⟨lo,up⟩,Fin.ext ?_⟩
    dsimp;omega

def frontier {n w : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (t : ℕ) : Ordered w :=
  let A := mask w σ t
  let B := mask w σ.symm t
  let k : Fin (w+1) := ⟨A.card,by have h := Finset.card_le_univ A;simpa using Nat.lt_succ_of_le h⟩
  have equal : B.card=A.card := by
    rw [mask_card _ _ hb,mask_card _ _ (bounded_symm hb),balance σ t]
  ⟨k,⟨A,by simp [k]⟩,⟨B,by simp [k,equal]⟩⟩

lemma state_ext {w : ℕ} {s t : Ordered w}
    (a : s.2.1.val=t.2.1.val) (b : s.2.2.val=t.2.2.val) : s=t := by
  rcases s with ⟨k,⟨A,Ak⟩,⟨B,Bk⟩⟩
  rcases t with ⟨l,⟨C,Cl⟩,⟨D,Dl⟩⟩
  change A=C at a
  change B=D at b
  subst C
  subst D
  have kl : k=l := Fin.ext ((mem_powersetCard.mp Ak).2.symm.trans (mem_powersetCard.mp Cl).2)
  subst l
  rfl

lemma ends {n w : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) :
    frontier σ hb 0=empty w ∧ frontier σ hb n=empty w := by
  have zero (τ : Equiv.Perm (Fin n)) : mask w τ 0=∅ := by ext a;simp [mem_mask]
  have finalMask (τ : Equiv.Perm (Fin n)) : mask w τ n=∅ := by
    ext a
    simp only [mem_mask,notMem_empty,iff_false]
    rintro ⟨i,_,h,_⟩
    exact (τ i).isLt.not_ge h
  constructor
  · exact state_ext (zero σ) (zero σ.symm)
  · exact state_ext (finalMask σ) (finalMask σ.symm)

end BandwidthOrbits
