import BandwidthTime

namespace BandwidthOrbits

def moveWalk {w n : ℕ} {s t s' t' : Ordered w} (hs : s=s') (ht : t=t') (x : Walk w n s t) :
    Walk w n s' t' := hs ▸ ht ▸ x

lemma move_mark {w n : ℕ} {s t s' t' : Ordered w} (hs : s=s') (ht : t=t')
    (x : Walk w n s t) (i : ℕ) : markAt (moveWalk hs ht x) i=markAt x i := by
  subst s';subst t';rfl

def writePerm {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i) :
    Walk w n (empty w) (empty w) :=
  moveWalk (ends σ hb).1 (ends σ hb).2 (tracePrefix σ hb hf n le_rfl)

lemma prefix_mark {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i : Fin n) (t : ℕ) (ht : t ≤ n) (hi : i.val<t) :
    markAt (tracePrefix σ hb hf t ht) i.val=(back σ.symm (bounded_symm hb) i,back σ hb i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    change (if i.val=t then _ else markAt (tracePrefix σ hb hf t _) i.val) = _
    by_cases eq : i.val=t
    · rw [if_pos eq]
      have v : (⟨t,by omega⟩ : Fin n)=i := Fin.ext eq.symm
      change (back σ.symm (bounded_symm hb) ⟨t,_⟩, back σ hb ⟨t,_⟩) = _
      rw [v]
    · rw [if_neg eq]
      exact ih (by omega) (by omega)

lemma write_mark {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i : Fin n) : markAt (writePerm σ hb hf) i.val = (back σ.symm (bounded_symm hb) i,back σ hb i) := by
  rw [writePerm,move_mark]
  exact prefix_mark _ _ _ _ _ _ i.isLt

end BandwidthOrbits
