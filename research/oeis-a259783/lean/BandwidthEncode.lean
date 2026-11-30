import BandwidthCut
import BandwidthWalk

namespace BandwidthOrbits

/-- The earlier partner of this new row, when that partner already lies before the cut. -/
def back {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) : Option (Fin w) :=
  if h : (σ v).val<v.val then
    some ⟨v.val-1-(σ v).val,by have b := hb v;rw [Nat.dist_eq_sub_of_le h.le] at b;omega⟩
  else none

lemma back_some {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) (a : Fin w) :
    back σ hb v=some a ↔ (σ v).val+a.val+1=v.val := by
  unfold back
  split_ifs with h
  · rw [Option.some.injEq,Fin.ext_iff]
    dsimp
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

lemma back_none {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (v : Fin n) :
    back σ hb v=none ↔ v.val ≤ (σ v).val := by
  unfold back
  split_ifs <;> simp_all

lemma cut_side {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ)
    (fixed : ∀ i, σ i ≠ i) (v : Fin n) :
    side (mask w σ v.val) (mask w σ (v.val+1))
      (back σ.symm (bounded_symm hb) v) (back σ hb v) := by
  let own := back σ.symm (bounded_symm hb) v
  have sel (i : Fin n) (a : Fin w) (old : i.val+a.val+1=v.val) :
      own=some a ↔ σ i=v := by
    rw [show own=some a ↔ _ from back_some σ.symm (bounded_symm hb) v a]
    constructor
    · intro e
      have h : σ.symm v=i := Fin.ext (by omega)
      simpa using (congrArg σ h).symm
    · intro e
      have h : i=σ.symm v := by rw [←e];simp
      rw [←h];exact old
  have future (i : Fin n) (a : Fin w) (old : i.val+a.val+1=v.val)
      (high : v.val ≤ (σ i).val) (rem : own ≠ some a) : v.val < (σ i).val := by
    by_contra! hh
    exact rem ((sel i a old).mpr (Fin.ext (le_antisymm hh high)))
  constructor
  · intro a ha
    have e := (back_some σ.symm (bounded_symm hb) v a).mp ha
    exact mem_mask.mpr ⟨σ.symm v,by omega,by simp,e⟩
  constructor
  · intro a ha rem
    obtain ⟨i,cut,high,old⟩ := mem_mask.mp ha
    have after := future i a old high rem
    have b := hb i
    rw [Nat.dist_eq_sub_of_le_right (cut.le.trans high)] at b
    omega
  · intro j
    constructor
    · intro hj
      obtain ⟨i,below,high,age⟩ := mem_mask.mp hj
      by_cases eq : i=v
      · subst i
        exact Or.inl ⟨by omega,(back_none σ hb v).mpr (by omega)⟩
      · have low : i.val<v.val := by
          have ne : i.val ≠ v.val := fun h => eq (Fin.ext h)
          omega
        let a : Fin w := ⟨j.val-1,by have h := j.isLt;omega⟩
        have old : i.val+a.val+1=v.val := by dsimp [a];omega
        have hA : a ∈ mask w σ v.val := mem_mask.mpr ⟨i,low,by omega,old⟩
        have keep : own ≠ some a := by
          intro choose
          have e := (sel i a old).mp choose
          rw [e] at high
          omega
        exact Or.inr ⟨a,hA,keep,by dsimp [a];omega⟩
    · rintro (⟨zero,noOld⟩|⟨a,ha,keep,next⟩)
      · have high := (back_none σ hb v).mp noOld
        have ne : (σ v).val ≠ v.val := fun e => fixed v (Fin.ext e)
        exact mem_mask.mpr ⟨v,by omega,by omega,by omega⟩
      · obtain ⟨i,lo,high,old⟩ := mem_mask.mp ha
        have later := future i a old high keep
        exact mem_mask.mpr ⟨i,by omega,by omega,by omega⟩

def cutWitness {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) (v : Fin n) :
    Witness (frontier σ hb v.val) (frontier σ hb (v.val+1)) := by
  have hsym (i : Fin n) : σ.symm i≠i := by
    intro eq
    apply hf i
    simpa using (congrArg σ eq).symm
  exact ⟨⟨back σ.symm (bounded_symm hb) v,back σ hb v⟩,cut_side σ hb hf v,
    cut_side σ.symm (bounded_symm hb) hsym v⟩

def tracePrefix {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    (t : ℕ) → (ht : t ≤ n) → Walk w t (frontier σ hb 0) (frontier σ hb t)
  | 0, _ => ⟨rfl⟩
  | t+1, ht => ⟨frontier σ hb t,
      tracePrefix σ hb hf t (by omega),cutWitness σ hb hf ⟨t,by omega⟩⟩

def encode {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    Walk w n (empty w) (empty w) := by
  have v := tracePrefix σ hb hf n le_rfl
  simpa only [(ends σ hb).1,(ends σ hb).2] using v

end BandwidthOrbits
