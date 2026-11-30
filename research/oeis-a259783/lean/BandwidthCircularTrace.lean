import BandwidthCircularStep

open Finset BandwidthRowSet BandwidthCircularStep

namespace BandwidthCircularTrace

/-- Convert fixed circular coordinates into the catalogue's moving frontier at time n. -/
def coordinate (w : ℕ) : ℕ → Mask w ≃ Mask w
  | 0 => Equiv.refl _
  | n+1 => (coordinate w n).trans (rotation w).symm

noncomputable def distribution {w : ℕ} (hw : 0<w) (n : ℕ) (s : Mask w) : ℕ :=
  (sparse hw^n) (boundary w) (coordinate w n s)

open Classical in
noncomputable def step {w : ℕ} (hw : 0<w) (n : ℕ) (s t : Mask w) : ℕ :=
  if transition hw (coordinate w n s) (coordinate w n t) then 1 else 0

open Classical in
theorem initial {w : ℕ} (hw : 0<w) (t : Mask w) :
    distribution hw 0 t=if boundary w=t then 1 else 0 := by
  simp [distribution,coordinate,Matrix.one_apply]

theorem forward {w : ℕ} (hw : 0<w) (n : ℕ) (t : Mask w) :
    distribution hw (n+1) t=∑ s,distribution hw n s*step hw n s t := by
  classical
  let A := sparse hw
  let v := fun u => (A^n) (boundary w) u * A u (coordinate w (n+1) t)
  have reindex := (coordinate w n).sum_comp v
  change (A^(n+1)) (boundary w) (coordinate w (n+1) t)=_
  rw [pow_succ,Matrix.mul_apply]
  change ∑ u,v u=_
  rw [←reindex]
  apply sum_congr rfl
  intro s _
  have back : roll (coordinate w (n+1) t)=coordinate w n t :=
    (rotation w).apply_symm_apply (coordinate w n t)
  change (A^n) (boundary w) (coordinate w n s)*
      (if transition hw (coordinate w n s) (roll (coordinate w (n+1) t)) then 1 else 0)=_
  rw [back]; rfl

def observed (w n : ℕ) : Mask w := (coordinate w n).symm (boundary w)

theorem closed_trace (n : ℕ) : OMA.S_oeis_a259783.sequence n=
    distribution (w:=10) (by decide) n (observed 10 n) := by
  unfold distribution observed
  rw [Equiv.apply_symm_apply,catalogue_sparse]

end BandwidthCircularTrace
