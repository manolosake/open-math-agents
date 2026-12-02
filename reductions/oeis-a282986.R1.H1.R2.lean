import OMAReductions.R_oeis_a282986_R1

-- Credit: @manolosake

namespace OMA.R_oeis_a282986_R1_H1_R2
open OMA.S_oeis_a282986

/-- A moving half-plane of the two-dimensional automaton is translated by four
cells every four steps. It includes the first 22 lattice columns at the front. -/
def H1 : Prop :=
  ∀ t : ℕ, 30 ≤ t → ∀ x y : ℤ, x ≤ 21 - (t : ℤ) →
    cell 541 (t + 4) (x - 4) y = cell 541 t x y

/-- The remaining comparison is confined to the axis behind the outer columns. -/
def H2 : Prop :=
  ∀ t : ℕ, 30 ≤ t →
    (∀ j : ℕ, j < 14 → cell 541 (t + 4) (-(j : ℤ)) 0 = cell 541 t (-(j : ℤ)) 0) ∧
    (∀ j : ℕ, 14 ≤ j → j + 21 < t + 4 →
       cell 541 (t + 4) (-(j : ℤ)) 0 = cell 541 t (-((j - 4 : ℕ) : ℤ)) 0)

theorem main : H1 → H2 → OMA.R_oeis_a282986_R1.H1 := by
  intro front inner t ht
  obtain ⟨center, rest⟩ := inner t ht
  refine ⟨center, ?_⟩
  intro j hj _
  by_cases h : j + 21 < t + 4
  · exact rest j hj h
  · have e : -((j - 4 : ℕ) : ℤ) - 4 = -(j : ℤ) := by omega
    rw [← e]
    exact front t ht _ 0 (by omega)

end OMA.R_oeis_a282986_R1_H1_R2
