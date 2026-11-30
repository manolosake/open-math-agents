import BandwidthRowSet

namespace BandwidthRowSet

structure Path (w n : ℕ) (a b : Mask w) where
  state : Fin (n+1) → Mask w
  pick : Fin n → Fin (2*w+1)
  start : state 0=a
  finish : state (Fin.last n)=b
  step : ∀ i : Fin n, legal w (state i.castSucc) (state i.succ) (pick i)

abbrev Closed (w n : ℕ) := Path w n (boundary w) (boundary w)

variable {w n : ℕ}
def dest (x : Closed w n) (i : Fin n) := column w i.val (x.pick i)

theorem history (x : Closed w n) (t : Fin (n+1)) (z : ℤ) :
    used w t.val (x.state t) z ↔ z<0 ∨ ∃ i : Fin n, i.val<t.val ∧ z=dest x i := by
  induction t using Fin.induction with
  | zero => rw [x.start,boundary_used]; simp
  | succ i ih =>
    change used w (i.val+1) (x.state i.succ) z ↔ _
    rw [updated (x.step i)]
    change (z=dest x i ∨ used w i.castSucc.val (x.state i.castSucc) z) ↔ _
    rw [ih]
    simp only [Fin.val_succ,Fin.val_castSucc]
    constructor
    · rintro (eq|low|⟨j,hj,eq⟩)
      · exact Or.inr ⟨i,by omega,eq⟩
      · exact Or.inl low
      · exact Or.inr ⟨j,by omega,eq⟩
    · rintro (neg|⟨j,hj,eq⟩)
      · exact Or.inr (Or.inl neg)
      · by_cases last : j=i
        · exact Or.inl (last ▸ eq)
        · have different : j.val≠i.val := fun e => last (Fin.ext e)
          exact Or.inr (Or.inr ⟨j,by omega,eq⟩)

theorem new_at_time (x : Closed w n) (i : Fin n) :
    ¬ (dest x i < 0 ∨ ∃ j : Fin n, j.val < i.val ∧ dest x i = dest x j) := by
  intro earlier
  exact free_column (t:=i.val) (x.step i) ((history x i.castSucc _).mpr earlier)

theorem dest_bounds (x : Closed w n) (i : Fin n) : 0≤dest x i ∧ dest x i<n := by
  have fin := (history x (Fin.last n) (dest x i)).mpr (Or.inr ⟨i,i.isLt,rfl⟩)
  rw [x.finish,boundary_used] at fin
  exact ⟨le_of_not_gt (fun h => new_at_time x i (Or.inl h)),fin⟩

theorem dest_injective (x : Closed w n) : Function.Injective (dest x) := by
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt|same|gt
  · exact False.elim (new_at_time x j (Or.inr ⟨i,lt,eq.symm⟩))
  · exact Fin.ext same
  · exact False.elim (new_at_time x i (Or.inr ⟨j,gt,eq⟩))

def target (x : Closed w n) (i : Fin n) : Fin n :=
  ⟨(dest x i).toNat,by have := dest_bounds x i; omega⟩

theorem target_int (x : Closed w n) (i : Fin n) : ((target x i).val:ℤ)=dest x i :=
  Int.toNat_of_nonneg (dest_bounds x i).1

noncomputable def permutation (x : Closed w n) : Equiv.Perm (Fin n) := by
  have inj : Function.Injective (target x) := by
    intro i j h
    apply dest_injective x
    simpa only [target_int] using congrArg (fun k : Fin n => (k.val:ℤ)) h
  exact Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩

theorem permission (x : Closed w n) (i : Fin n) :
    permutation x i ≠ i ∧ Nat.dist (permutation x i).val i.val ≤ w := by
  have e := target_int x i
  change ((permutation x i).val:ℤ)=(i.val:ℤ)-w+(x.pick i).val at e
  have hi := (x.pick i).isLt
  have fixed := (x.step i).1
  constructor
  · intro eq
    rw [eq] at e
    omega
  · unfold Nat.dist
    omega

theorem determined {a b : Closed w n} (same : ∀ i, dest a i=dest b i) : a=b := by
  have picks : a.pick=b.pick := by
    funext i
    have e := same i
    unfold dest column at e
    apply Fin.ext
    omega
  have states : a.state=b.state := by
    funext t
    ext i
    rw [←read_slot w t.val (a.state t) i,←read_slot w t.val (b.state t) i,history,history]
    simp only [same]
  cases a; cases b
  congr

end BandwidthRowSet
