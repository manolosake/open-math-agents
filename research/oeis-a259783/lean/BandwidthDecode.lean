import BandwidthPartners

namespace BandwidthOrbits

abbrev Admissible (w n : ℕ) := {σ : Equiv.Perm (Fin n) // Bounded w σ ∧ ∀ i, σ i≠i}

noncomputable def mate {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i : Fin n) : Fin n :=
  ((path_facts hw x).2.1 i).choose

lemma mate_eq {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i j : Fin n) :
    mate hw x i=j ↔ link (leftMark x) (rightMark x) i.val j.val := by
  have u := (path_facts hw x).2.1 i
  have good : link (leftMark x) (rightMark x) i.val (mate hw x i).val := u.choose_spec.1
  constructor
  · rintro rfl
    exact good
  · intro hj
    exact u.unique good hj

noncomputable def readPerm {w n : ℕ} (hw : 0 < w) (x : Closed w n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (mate hw x) (by
    constructor
    · intro i j eq
      have h := (path_facts hw x).2.2 (mate hw x i)
      exact h.unique ((mate_eq hw x _ _).mp rfl) ((mate_eq hw x _ _).mp eq.symm)
    · intro j
      obtain ⟨i,hi,_⟩ := (path_facts hw x).2.2 j
      exact ⟨i,(mate_eq hw x i j).mpr hi⟩)

noncomputable def decode {w n : ℕ} (hw : 0 < w) (x : Closed w n) : Admissible w n := by
  let σ := readPerm hw x
  have good (i : Fin n) : link (leftMark x) (rightMark x) i.val (σ i).val := (mate_eq hw x _ _).mp rfl
  refine ⟨σ,fun i => (link_bounds (good i)).2,?_⟩
  intro i h
  exact (link_bounds (good i)).1 (congrArg Fin.val h.symm)

/-- A row's earlier-partner choice is uniquely determined by its actual mate. -/
lemma read_back {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ)
    (p q : ℕ → Option (Fin w)) (law : ∀ i j : Fin n, σ i=j ↔ link p q i.val j.val)
    (age : ∀ k < n, ∀ a, q k=some a → a.val<k) (i : Fin n) : back σ hb i=q i.val := by
  cases qval : q i.val with
  | none =>
    apply (back_none σ hb i).mpr
    rcases (law i (σ i)).mp rfl with ⟨a,ha,_⟩|⟨a,_,h⟩
    · rw [qval] at ha;contradiction
    · omega
  | some a =>
    have av := age i.val i.isLt a qval
    let j : Fin n := ⟨i.val-1-a.val,by have h := i.isLt;omega⟩
    have id : j.val+a.val+1=i.val := by dsimp [j];omega
    have eq := (law i j).mpr (Or.inl ⟨a,qval,id⟩)
    apply (back_some σ hb i a).mpr
    rwa [eq]

lemma decoded_choices {w n : ℕ} (hw : 0 < w) (x : Closed w n) (i : Fin n) :
    let σ := (decode hw x).val
    let hb := (decode hw x).property.1
    (back σ.symm (bounded_symm hb) i, back σ hb i)=markAt x i.val := by
  let σ := (decode hw x).val
  let hb := (decode hw x).property.1
  have law : ∀ i j : Fin n, σ i=j ↔ link (leftMark x) (rightMark x) i.val j.val := mate_eq hw x
  have rev : ∀ i j : Fin n, σ.symm i=j ↔ link (rightMark x) (leftMark x) i.val j.val := by
    intro i j
    rw [Equiv.symm_apply_eq,eq_comm,law]
    exact or_comm
  have age := (path_facts hw x).1
  apply Prod.ext
  · exact read_back σ.symm (bounded_symm hb) _ _ rev age.1 i
  · exact read_back σ hb _ _ law age.2 i

end BandwidthOrbits
