import BandwidthLump
import BandwidthOrbits
import BandwidthTransfer

namespace BandwidthOrbits
open Finset Matrix

def flip (w : ℕ) : Ordered w ≃ Ordered w where
  toFun := transpose
  invFun := transpose
  left_inv x := by rcases x with ⟨k,a,b⟩; rfl
  right_inv x := by rcases x with ⟨k,a,b⟩; rfl

def empty (w : ℕ) : Ordered w :=
  ⟨0,⟨∅,by simp⟩,⟨∅,by simp⟩⟩

lemma empty_singleton {w : ℕ} (x : Ordered w) (h : forget x=forget (empty w)) : x=empty w := by
  rcases (fiber x _).mp h with v|v <;> exact v

/-- An explicit state transition in the paired frontier. Own marks the old endpoint consumed
by the new vertex on the other side. A missing choice on the other side opens slot zero. -/
def side {w : ℕ} (A B : Finset (Fin w)) (own other : Option (Fin w)) : Prop :=
  (∀ i, own=some i → i∈A) ∧
  (∀ i∈A, own≠some i → i.val+1<w) ∧
  ∀ j, j∈B ↔ (j.val=0 ∧ other=none) ∨ ∃ i∈A, own≠some i ∧ i.val+1=j.val

abbrev Witness {w : ℕ} (s t : Ordered w) :=
  {p : Option (Fin w) × Option (Fin w) //
    side s.2.1.val t.2.1.val p.1 p.2 ∧ side s.2.2.val t.2.2.val p.2 p.1}

noncomputable def transfer (w : ℕ) : Matrix (Ordered w) (Ordered w) ℚ :=
  fun s t => Nat.card (Witness s t)

def swapWitness {w : ℕ} (s t : Ordered w) : Witness (flip w s) (flip w t) ≃ Witness s t where
  toFun x := ⟨x.val.swap,x.property.2,x.property.1⟩
  invFun x := ⟨x.val.swap,x.property.2,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma symmetric (w : ℕ) (s t : Ordered w) : transfer w (flip w s) (flip w t)=transfer w s t := by
  unfold transfer
  exact_mod_cast Nat.card_congr (swapWitness s t)

noncomputable def representative (w : ℕ) (u : Orbit w) : Ordered w := (forget_onto w u).choose
lemma representative_class (w : ℕ) (u : Orbit w) : forget (representative w u)=u :=
  (forget_onto w u).choose_spec

noncomputable def folded (w : ℕ) : Matrix (Orbit w) (Orbit w) ℚ := by
  classical
  exact BandwidthLump.quotient forget (representative w) (transfer w)

lemma folded_entries (w n : ℕ) (i : Ordered w) :
    ((transfer w)^n) i (empty w) = ((folded w)^n) (forget i) (forget (empty w)) := by
  classical
  apply BandwidthLump.entry forget (representative w) (transfer w) _ (empty w) empty_singleton
  intro s u
  let r := representative w (forget s)
  have eq : forget r=forget s := representative_class _ _
  rcases (fiber r s).mp eq with hh|hh
  · change _ = BandwidthLump.fiberSum forget (transfer w) r u
    rw [hh]
  · change _ = BandwidthLump.fiberSum forget (transfer w) r u
    rw [hh]
    exact (BandwidthLump.flip_fiber forget (transfer w) (flip w)
      (fun x => forget_transpose x) (symmetric w) s u).symm

theorem width_ten_recurrence :
    ∃ c : Fin 92890 → ℚ, ∀ n,
      ((transfer 10)^(n+92890)) (empty 10) (empty 10) =
      ∑ j : Fin 92890, c j * ((transfer 10)^(n+j.val)) (empty 10) (empty 10) := by
  classical
  let u := forget (empty 10)
  let eq := Fintype.equivFinOfCardEq count_ten
  let E := Matrix.reindexAlgEquiv ℚ ℚ eq
  let T := E (folded 10)
  have val (k : ℕ) : (T^k) (eq u) (eq u) = ((transfer 10)^k) (empty 10) (empty 10) := by
    change (E (folded 10)^k) _ _ = _
    rw [←map_pow,folded_entries]
    change ((folded 10)^k) (eq.symm (eq u)) (eq.symm (eq u))=_
    simp [u]
  obtain ⟨c,h⟩ := BandwidthTransfer.entry_recurrence T (eq u) (eq u)
  refine ⟨c,fun n => ?_⟩
  simpa only [val] using h n

end BandwidthOrbits
