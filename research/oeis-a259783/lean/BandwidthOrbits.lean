import Mathlib

namespace BandwidthOrbits
open Finset

/-- Possible sets of k unmatched slots in one side of a bandwidth-w window. -/
abbrev Shell (w k : ℕ) := ↥((univ : Finset (Fin w)).powersetCard k)

/-- Transposition interchanges the unmatched row and column sets. -/
abbrev Ordered (w : ℕ) := (k : Fin (w+1)) × (Shell w k × Shell w k)
abbrev Orbit (w : ℕ) := (k : Fin (w+1)) × Sym2 (Shell w k)

def forget {w : ℕ} (s : Ordered w) : Orbit w := ⟨s.1,Sym2.mk s.2.1 s.2.2⟩
def transpose {w : ℕ} (s : Ordered w) : Ordered w := ⟨s.1,s.2.swap⟩
lemma forget_transpose {w : ℕ} (s : Ordered w) : forget (transpose s)=forget s := by
  rcases s with ⟨k,a,b⟩
  dsimp [forget,transpose]
  rw [Sym2.eq_swap]

lemma forget_onto (w : ℕ) : Function.Surjective (forget (w:=w)) := by
  rintro ⟨k,x⟩
  induction x using Sym2.ind with
  | _ a b => exact ⟨⟨k,a,b⟩,rfl⟩

lemma fiber {w : ℕ} (s t : Ordered w) :
    forget s=forget t ↔ s=t ∨ s=transpose t := by
  rcases s with ⟨k,a,b⟩
  rcases t with ⟨l,c,d⟩
  constructor
  · intro eq
    have kl := congrArg Sigma.fst eq
    change k=l at kl
    subst l
    have pp : Sym2.mk a b=Sym2.mk c d := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
    rcases Sym2.eq_iff.mp pp with h|h
    · rcases h with ⟨rfl,rfl⟩; exact Or.inl rfl
    · rcases h with ⟨rfl,rfl⟩; exact Or.inr rfl
  · rintro (h|h)
    · exact congrArg forget h
    · exact (congrArg forget h).trans (forget_transpose _)

lemma shell_card (w k : ℕ) : Fintype.card (Shell w k)=w.choose k := by
  simp [Shell]

theorem count (w : ℕ) : Fintype.card (Orbit w)=
    ∑ k ∈ range (w+1), (w.choose k+1).choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Sym2.card,shell_card]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => (w.choose k+1).choose 2) (w+1)

lemma count_ten : Fintype.card (Orbit 10)=92890 := by
  rw [count]
  decide

end BandwidthOrbits
