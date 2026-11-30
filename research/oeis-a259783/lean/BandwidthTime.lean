import BandwidthEncode

namespace BandwidthOrbits
open Finset

abbrev Marks (w : ℕ) := Option (Fin w) × Option (Fin w)

def markAt {w : ℕ} : {n : ℕ} → {s t : Ordered w} → Walk w n s t → ℕ → Marks w
  | 0, _, _, _, _ => (none,none)
  | n+1, _, _, ⟨_,old,e⟩, i => if i=n then e.val else markAt old i

def stateAt {w : ℕ} : {n : ℕ} → {s t : Ordered w} → Walk w n s t → ℕ → Ordered w
  | 0, s, _, _, _ => s
  | n+1, _, t, ⟨_,old,_⟩, i => if i=n+1 then t else stateAt old i

lemma initially {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) : stateAt x 0=s := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih => rcases x with ⟨u,x,e⟩;simp [stateAt,ih]

lemma finallyAt {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) : stateAt x n=t := by
  cases n with
  | zero => exact x.down
  | succ n => rcases x with ⟨u,x,e⟩;simp [stateAt]

lemma state_step {w n : ℕ} {s t : Ordered w} (x : Walk w n s t) (i : ℕ) (hi : i<n) :
    ∃ e : Witness (stateAt x i) (stateAt x (i+1)), e.val=markAt x i := by
  induction n generalizing s t with
  | zero => omega
  | succ n ih =>
    rcases x with ⟨u,old,e⟩
    let X : Walk w (n+1) s t := ⟨u,old,e⟩
    change ∃ f : Witness (stateAt X i) (stateAt X (i+1)), f.val=markAt X i
    by_cases eq : i=n
    · subst i
      have s0 : stateAt X n=u := by simp [X,stateAt,finallyAt]
      have s1 := finallyAt X
      have mark : markAt X n=e.val := by simp [X,markAt]
      rw [s0,s1,mark]
      exact ⟨e,rfl⟩
    · have s0 : stateAt X i=stateAt old i := by simp [X,stateAt,show i≠n+1 by omega]
      have s1 : stateAt X (i+1)=stateAt old (i+1) := by simp [X,stateAt,eq]
      have mark : markAt X i=markAt old i := by simp [X,markAt,eq]
      rw [s0,s1,mark]
      exact ih old (by omega)

lemma next_unique {w : ℕ} {s t u : Ordered w} (e : Witness s t) (f : Witness s u)
    (h : e.val=f.val) : t=u := by
  apply state_ext
  · ext j
    rw [e.property.1.2.2 j,f.property.1.2.2 j,h]
  · ext j
    rw [e.property.2.2.2 j,f.property.2.2.2 j,h]

lemma paths_determined {w n : ℕ} {s t u : Ordered w} (x : Walk w n s t) (y : Walk w n s u)
    (h : ∀ i < n, markAt x i=markAt y i) :
    (⟨t,x⟩ : (z : Ordered w) × Walk w n s z) = ⟨u,y⟩ := by
  induction n generalizing t u with
  | zero =>
    have xt := x.down
    have yu := y.down
    subst t;subst u
    have xy : x=y := Subsingleton.elim (α:=PLift (s=s)) x y
    rw [xy]
  | succ n ih =>
    rcases x with ⟨a,X,e⟩
    rcases y with ⟨b,Y,f⟩
    have h0 : ∀ i < n, markAt X i=markAt Y i := by
      intro i hi
      simpa only [markAt,if_neg (Nat.ne_of_lt hi)] using h i (by omega)
    have pre := ih X Y h0
    cases pre
    have last : e.val=f.val := by simpa [markAt] using h n (by omega)
    have dest := next_unique e f last
    subst u
    have ef : e=f := Subtype.ext last
    subst f
    rfl

end BandwidthOrbits
