import BandwidthParityBoundary
import BandwidthParityPade

/-! # The exact parity period and the resulting unconditional rational lower bound -/

namespace BandwidthParity
open Finset
open OMA.S_oeis_a259783

def residue (n : ℕ) : F := if isOddResidue n then 1 else 0

theorem actual_residue (n : ℕ) : (sequence n : F) = residue n := parity n

theorem residue_congr (a b : ℕ) (h : a%110 = b%110) : residue a = residue b :=
  congrArg (fun k : ℕ => if (1650279742094925635282617685:ℕ).testBit k then (1:F) else 0) h

private theorem observed_small : ∀ i : Fin 176, Pade.lane 176 Pade.s i.val = residue i.val := by
  decide +kernel

theorem observed_after (N i : ℕ) (hi : i<176) :
    Pade.S.coeff i = (sequence (110*N+i) : F) := by
  rw [Pade.at_lane,actual_residue]
  exact (observed_small ⟨i,hi⟩).trans (residue_congr _ _ (by simp [Nat.add_mod]))

set_option maxRecDepth 6000 in
/-- The lower bound applies to every possible starting index and arbitrary rational coefficients. -/
theorem lower_eighty_eight (r N : ℕ) (h : HasRecurrence r N) : 88 ≤ r := by
  by_contra! short
  obtain ⟨c,law⟩ := h
  let f := fun i => sequence (110*N+i)
  have certificate := BandwidthPade.from_prefix (d:=88) (p:=2) (by decide)
    f Pade.S Pade.P Pade.Q (observed_after N) Pade.degrees.1 Pade.degrees.2
    Pade.coprime Pade.truncated
  obtain ⟨m,_,bad⟩ := certificate r short c
  apply bad
  simpa only [f,Nat.add_assoc] using law (110*N+(m+1)) (by omega)

set_option maxRecDepth 3000 in
private theorem small_recurrence : ∀ i : Fin 110,
    residue (i.val+88) = residue i.val + residue (i.val+22) +
      residue (i.val+44) + residue (i.val+66) := by decide +kernel

theorem binary_recurrence (n : ℕ) :
    (sequence (n+88) : F) = (sequence n : F) + (sequence (n+22) : F) +
      (sequence (n+44) : F) + (sequence (n+66) : F) := by
  simp only [actual_residue]
  have g (k : ℕ) : residue (n%110+k) = residue (n+k) :=
    residue_congr _ _ (Nat.mod_add_mod ..)
  have e := small_recurrence ⟨n%110, Nat.mod_lt _ (by decide)⟩
  change residue (n%110+88) = residue (n%110) + residue (n%110+22) +
    residue (n%110+44) + residue (n%110+66) at e
  rw [g 88,g 22,g 44,g 66,residue_congr (n%110) n (Nat.mod_mod ..)] at e
  exact e

/-- Over the binary field the order 88 just exhibited is minimal even on a tail. -/
theorem binary_minimal (r N : ℕ) (c : Fin r → F)
    (law : ∀ n, N≤n → (sequence (n+r) : F) = ∑ j : Fin r,c j*(sequence (n+j.val):F)) :
    88 ≤ r := by
  by_contra! short
  let f := fun i => (sequence (110*N+i) : F)
  have block : (Matrix.of fun i j : Fin 88 => f (i.val+1+j.val)).det ≠ 0 := by
    have eq : (Matrix.of fun i j : Fin 88 => Pade.S.coeff (i.val+1+j.val)) =
        Matrix.of fun i j : Fin 88 => f (i.val+1+j.val) := by
      ext i j
      exact observed_after N _ (by have := i.isLt; have := j.isLt; omega)
    exact eq ▸ Pade.nonzero_hankel
  obtain ⟨m,_,bad⟩ := BandwidthHankel.finite_obstruction f block r short c
  apply bad
  simpa only [f,Nat.add_assoc] using law (110*N+(m+1)) (by omega)

set_option maxRecDepth 5000 in
private theorem distinguish : ∀ k : Fin 110, k.val ≠ 0 →
    ∃ i : Fin 110, residue (i.val+k.val) ≠ residue i.val := by decide +kernel

theorem period_dvd (p : ℕ) (hp : ∀ n, (sequence (n+p):F) = (sequence n : F)) : 110 ∣ p := by
  apply Nat.dvd_of_mod_eq_zero
  by_contra bad
  let k : Fin 110 := ⟨p%110,Nat.mod_lt _ (by decide)⟩
  obtain ⟨i,hi⟩ := distinguish k bad
  apply hi
  have e := hp i.val
  simp only [actual_residue] at e
  exact (residue_congr (i.val+k.val) (i.val+p) (Nat.add_mod_mod ..)).trans e

end BandwidthParity
