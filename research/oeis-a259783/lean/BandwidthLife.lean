import BandwidthFold

namespace BandwidthOrbits
open Finset

/-- At a cut k, endpoint i is represented by the unique age a with i+a+1=k. -/
def pending {w : ℕ} (S : Finset (Fin w)) (k i : ℕ) : Prop :=
  ∃ a∈S, i+a.val+1=k

def hits {w : ℕ} (p : Option (Fin w)) (k i : ℕ) : Prop := ∃ a : Fin w, p=some a ∧ i+a.val+1=k

lemma earlier_pending {w k i : ℕ} {S : Finset (Fin w)} (h : pending S k i) : i<k := by
  obtain ⟨a,_,eq⟩ := h
  omega

lemma hit_pending {w k i : ℕ} {S T : Finset (Fin w)} {p q : Option (Fin w)}
    (step : side S T p q) (h : hits p k i) : pending S k i := by
  obtain ⟨a,h,old⟩ := h
  exact ⟨a,step.1 a h,old⟩

lemma pending_succ {w k i : ℕ} (hw : 0 < w) {S T : Finset (Fin w)} {p q : Option (Fin w)}
    (step : side S T p q) :
    pending T (k+1) i ↔ (i=k ∧ q=none) ∨ (pending S k i ∧ ¬hits p k i) := by
  constructor
  · rintro ⟨b,hb,age⟩
    rcases (step.2.2 b).mp hb with h|⟨a,ha,rem,ab⟩
    · exact Or.inl ⟨by omega,h.2⟩
    · have old : i+a.val+1=k := by omega
      refine Or.inr ⟨⟨a,ha,old⟩,?_⟩
      rintro ⟨a',ch,old'⟩
      have eq : a=a' := Fin.ext (by omega)
      exact rem (eq ▸ ch)
  · rintro (⟨rfl,qnone⟩|⟨⟨a,ha,old⟩,nohit⟩)
    · let z : Fin w := ⟨0,hw⟩
      exact ⟨z,(step.2.2 z).mpr (Or.inl ⟨rfl,qnone⟩),by simp [z]⟩
    · have rem : p≠some a := fun h => nohit ⟨a,h,old⟩
      let b : Fin w := ⟨a.val+1,step.2.1 a ha rem⟩
      exact ⟨b,(step.2.2 b).mpr (Or.inr ⟨a,ha,rem,rfl⟩),by dsimp [b];omega⟩

noncomputable def hitCount {w : ℕ} (p : ℕ → Option (Fin w)) (k i : ℕ) : ℕ := by
  classical
  exact ((range k).filter fun j => hits (p j) j i).card

lemma hitCount_succ {w : ℕ} (p : ℕ → Option (Fin w)) (k i : ℕ) [Decidable (hits (p k) k i)] :
    hitCount p (k+1) i = hitCount p k i + if hits (p k) k i then 1 else 0 := by
  classical
  by_cases h : hits (p k) k i <;> simp [hitCount,range_add_one,filter_insert,h]

/-- Along a closed path, each endpoint opened at its birth is consumed exactly once. -/
theorem lifetime {w n : ℕ} (hw : 0 < w) (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (last : S n=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k))
    (i : ℕ) (hi : i<n) : hitCount p n i=if q i=none then 1 else 0 := by
  classical
  have audit (k : ℕ) (hk : k ≤ n) :
      hitCount p k i+(if pending (S k) k i then 1 else 0) =
      if i<k ∧ q i=none then 1 else 0 := by
    induction k with
    | zero => simp [hitCount,first,pending]
    | succ k ih =>
      have old := ih (by omega)
      have step := steps k (by omega)
      rw [hitCount_succ]
      by_cases eq : i=k
      · subst i
        have no : ¬pending (S k) k k := fun h => (Nat.lt_irrefl k) (earlier_pending h)
        have nh : ¬hits (p k) k k := fun h => no (hit_pending step h)
        have fate := pending_succ (k:=k) (i:=k) hw step
        simp only [no,nh,if_false,add_zero,lt_self_iff_false,false_and] at old
        simp [fate,no,nh,old]
      · have lt : i<k+1 ↔ i<k := by omega
        have fate := pending_succ (k:=k) (i:=i) hw step
        by_cases hit : hits (p k) k i
        · have occ := hit_pending step hit
          simp only [occ,if_true] at old
          simpa [fate,hit,eq,lt] using old
        · simpa [fate,hit,eq,lt] using old
  have eq := audit n le_rfl
  simpa [last,pending,hi] using eq

end BandwidthOrbits
