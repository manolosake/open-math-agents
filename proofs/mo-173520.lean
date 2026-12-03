import OMAStatements.S_mo_173520

/-- The Frobenius number identifies exactly the missing largest integer. -/
theorem OMA.solution : type_of% @OMA.S_mo_173520.main := by
  intro a b cop ha hb
  have largest := frobeniusNumber_iff.mp (frobeniusNumber_pair cop ha hb)
  have mem (k : ℕ) : k ∈ AddSubmonoid.closure ({a,b} : Set ℕ) ↔
      ∃ i j : ℕ, k = i*a + j*b := by
    rw [AddSubmonoid.mem_closure_pair]
    constructor
    · rintro ⟨i,j,h⟩
      exact ⟨i,j,by simpa [nsmul_eq_mul] using h.symm⟩
    · rintro ⟨i,j,h⟩
      exact ⟨i,j,by simpa [nsmul_eq_mul] using h.symm⟩
  exact ⟨fun h => largest.1 ((mem _).mpr h),fun k hk => (mem k).mp (largest.2 k hk)⟩
