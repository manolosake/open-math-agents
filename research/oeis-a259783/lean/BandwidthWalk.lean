import BandwidthFold

namespace BandwidthOrbits
open Finset Matrix

/-- A walk keeps both choices at every step, so repeated edges retain their multiplicity. -/
def Walk (w : ℕ) : ℕ → Ordered w → Ordered w → Type
  | 0, s, t => PLift (s=t)
  | n+1, s, t => (u : Ordered w) × (Walk w n s u × Witness u t)

instance walkFinite (w n : ℕ) (s t : Ordered w) : Finite (Walk w n s t) := by
  classical
  induction n generalizing s t with
  | zero => dsimp [Walk];infer_instance
  | succ n ih =>
    change Finite ((u : Ordered w) × (Walk w n s u × Witness u t))
    infer_instance

theorem walk_card (w n : ℕ) (s t : Ordered w) :
    (Nat.card (Walk w n s t):ℚ)=((transfer w)^n) s t := by
  classical
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,one_apply]
    by_cases h : s=t
    · subst t
      simp [Walk,Nat.card_eq_fintype_card]
    · haveI : IsEmpty (PLift (s=t)) := ⟨fun p => h p.down⟩
      simp [Walk,h]
  | succ n ih =>
    change (Nat.card ((u : Ordered w) × (Walk w n s u × Witness u t)):ℚ)=_
    rw [Nat.card_sigma,pow_succ,mul_apply]
    push_cast
    apply sum_congr rfl
    intro u _
    rw [Nat.card_prod,Nat.cast_mul,ih]
    rfl

end BandwidthOrbits
