import BandwidthRestart

namespace BandwidthRestart

/-- An obstruction on the shifted initial window makes the maximal recurrence reversible. -/
theorem reversible {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ t : Fin D → ℚ, ∃ n < D+1, s (n+1+D) ≠ ∑ j : Fin D,t j*s (n+1+j.val)) :
    c 0 ≠ 0 := by
  intro hzero
  obtain ⟨n,_,bad⟩ := block (fun j => c j.succ)
  have h := law n
  rw [Fin.sum_univ_succ] at h
  simp only [hzero,zero_mul,zero_add,Fin.val_succ] at h
  apply bad
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem minimal {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ r, r < D+1 → ∀ t : Fin r → ℚ, ∃ n < D+1,
      s (n+1+r) ≠ ∑ j : Fin r,t j*s (n+1+j.val))
    (r N : ℕ) (t : Fin r → ℚ) (eventual : ∀ n, N≤n → s (n+r)=∑ j : Fin r,t j*s (n+j.val)) :
    D+1 ≤ r := by
  by_contra! short
  have hc := reversible s c law (block D (by omega))
  obtain ⟨n,_,bad⟩ := block r short t
  exact bad (restart (Nat.zero_lt_succ D) s c hc law r N t eventual (n+1))

end BandwidthRestart
