import BandwidthDecode
import BandwidthMark
import OMAStatements.S_oeis_a259783

namespace BandwidthOrbits
open Finset OMA.S_oeis_a259783

private lemma back_hits {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (i j : Fin n) :
    hits (back σ hb i) i.val j.val ↔ σ i=j ∧ j.val < i.val := by
  constructor
  · rintro ⟨a,ha,old⟩
    have tied := (back_some σ hb i a).mp ha
    exact ⟨Fin.ext (by omega),by omega⟩
  · rintro ⟨eq,old⟩
    cases pick : back σ hb i with
    | none =>
      have late := (back_none σ hb i).mp pick
      rw [eq] at late
      omega
    | some a =>
      have tied := (back_some σ hb i a).mp pick
      rw [eq] at tied
      exact ⟨a,rfl,tied⟩

lemma written_links {w n : ℕ} (σ : Equiv.Perm (Fin n)) (hb : Bounded w σ) (hf : ∀ i, σ i≠i)
    (i j : Fin n) : link (leftMark (writePerm σ hb hf)) (rightMark (writePerm σ hb hf)) i.val j.val
      ↔ σ i=j := by
  unfold link leftMark rightMark
  rw [write_mark σ hb hf i,write_mark σ hb hf j]
  simp only [back_hits,Equiv.symm_apply_eq]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact h
    · exact h.symm
  · intro eq
    have ne : i.val≠j.val := fun h => hf i (eq.trans (Fin.ext h).symm)
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact Or.inr ⟨eq.symm,lo⟩
    · exact Or.inl ⟨eq,hi⟩

/-- Closed frontier walks, including all edge multiplicities, biject with bounded derangements. -/
noncomputable def equivalence (w n : ℕ) (hw : 0 < w) : Admissible w n ≃ Closed w n where
  toFun σ := writePerm σ.val σ.property.1 σ.property.2
  invFun x := decode hw x
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change mate hw (writePerm σ.val σ.property.1 σ.property.2) i=σ.val i
    apply (mate_eq hw _ _ _).mpr
    exact (written_links σ.val σ.property.1 σ.property.2 i _).mpr rfl
  right_inv x := by
    let v := decode hw x
    let y := writePerm v.val v.property.1 v.property.2
    have marks (i : ℕ) (hi : i<n) : markAt y i=markAt x i := by
      let j : Fin n := ⟨i,hi⟩
      exact (write_mark v.val v.property.1 v.property.2 j).trans (decoded_choices hw x j)
    have e := paths_determined y x marks
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

lemma counted (n : ℕ) : Nat.card (Admissible 10 n)=sequence n := by
  classical
  let F := (univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ∀ i, σ i≠i ∧ Nat.dist (σ i).val i.val ≤ 10
  let e : Admissible 10 n ≃ ↥F :=
    { toFun := fun σ => ⟨σ.val,mem_filter.mpr ⟨mem_univ _,fun i => ⟨σ.property.2 i,σ.property.1 i⟩⟩⟩
      invFun := fun σ => ⟨σ.val,fun i => ((mem_filter.mp σ.property).2 i).2,
        fun i => ((mem_filter.mp σ.property).2 i).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Nat.card (Admissible 10 n)=Nat.card ↥F := Nat.card_congr e
    _ = F.card := by simp [Nat.card_eq_fintype_card]
    _ = sequence n := by
      unfold OMA.S_oeis_a259783.sequence
      apply congrArg Finset.card
      ext σ
      simp [F]

lemma actual_entry (n : ℕ) : (sequence n:ℚ)=((transfer 10)^n) (empty 10) (empty 10) := by
  rw [←counted, Nat.card_congr (equivalence 10 n (by decide))]
  exact walk_card 10 n (empty 10) (empty 10)

/-- The target counts have the conjectured upper recurrence from the empty permutation onward. -/
theorem actual_recurrence : HasRecurrence 92890 0 := by
  obtain ⟨c,law⟩ := width_ten_recurrence
  refine ⟨c,fun n _ => ?_⟩
  simpa only [actual_entry] using law n

end BandwidthOrbits
