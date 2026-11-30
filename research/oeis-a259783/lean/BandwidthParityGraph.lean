import BandwidthParityEveryWidth

/-! # The parity test is the connectedness of a graph on w+1 vertices -/

namespace BandwidthParityGeneral
open Finset Relation
variable {w : ℕ}

def leftVertex (hw : 0 < w) (t : ℕ) : Fin (w+1) :=
  ⟨t%w, (Nat.mod_lt _ hw).trans (Nat.lt_succ_self _)⟩

def rightVertex (w t : ℕ) : Fin (w+1) := ⟨t%(w+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- One edge for each of the w zero conditions at the right end of the length-n band. -/
def edge (hw : 0 < w) (n : ℕ) (a b : Fin (w+1)) : Prop :=
  ∃ i : Fin w, a=leftVertex hw (n+w+i.val) ∧ b=rightVertex w (n+w+i.val)

/-- Reachability with the edges traversable in either direction. -/
def joined (hw : 0 < w) (n : ℕ) : Prop :=
  ∀ a : Fin (w+1), EqvGen (edge hw n) 0 a

def vertexValue (y : Fin w → F) (a : Fin (w+1)) : F := potential w (seedValue y) a.val

theorem zero_vertex (hw : 0 < w) (y : Fin w → F) : vertexValue y 0=0 := by
  simp [vertexValue,potential,show 0≠w by omega]

theorem at_vertices (hw : 0 < w) (y : Fin w → F) (t : ℕ) :
    extension y t=vertexValue y (leftVertex hw t)+vertexValue y (rightVertex w t) := rfl

/-- Encode a vertex potential normalized at zero by one wraparound difference
and w-1 consecutive differences. -/
def seedOf (z : Fin (w+1) → F) (i : Fin w) : F :=
  if i.val=0 then z (Fin.last w)
  else z i.castSucc + z ⟨i.val-1,by have := i.isLt; omega⟩

theorem read_seedOf (hw : 0 < w) (z : Fin (w+1) → F) (hz : z 0=0) (a : Fin (w+1)) :
    vertexValue (seedOf z) a=z a := by
  have low (m : ℕ) (hm : m<w) :
      (∑ k ∈ range m,seedValue (seedOf z) (k+1)) = z ⟨m,by omega⟩ := by
    induction m with
    | zero => simpa using hz.symm
    | succ m ih =>
      have hm0 : m<w := by omega
      rw [sum_range_succ,ih hm0]
      simp only [seedValue,hm,dif_pos,seedOf,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
        Fin.castSucc_mk]
      rw [add_left_comm,double,add_zero]
  by_cases h : a.val=w
  · have e : a=Fin.last w := Fin.ext h
    subst a
    simp [vertexValue,potential,seedValue,seedOf,hw]
  · have lt : a.val<w := by have := a.isLt; omega
    simpa [vertexValue,potential,h] using low a.val lt

theorem zero_sum_iff_equal (a b : F) : a+b=0 ↔ a=b :=
  (by decide : ∀ x y : F,x+y=0 ↔ x=y) a b

theorem respects_iff (hw : 0 < w) (n : ℕ) (y : Fin w → F) : rightZero n y ↔
    ∀ a b, edge hw n a b → vertexValue y a=vertexValue y b := by
  constructor
  · rintro h _ _ ⟨i,rfl,rfl⟩
    exact (zero_sum_iff_equal ..).mp ((at_vertices hw y _).symm.trans (h i))
  · intro h i
    rw [at_vertices hw,zero_sum_iff_equal]
    exact h _ _ ⟨i,rfl,rfl⟩

theorem constant_on_paths {α : Type*} {R : α → α → Prop} (z : α → F)
    (edge_eq : ∀ a b, R a b → z a=z b) {a b} (path : EqvGen R a b) : z a=z b := by
  induction path with
  | rel x y h => exact edge_eq _ _ h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b

/-- The determinant is nonzero over the binary field exactly when the right boundary graph
is connected. This reduces an n-by-n determinant to w pairs of residue classes. -/
theorem odd_iff_joined (hw : 0 < w) (n : ℕ) : (count w n : F)=1 ↔ joined hw n := by
  classical
  rw [count_det]
  have binary : ∀ a : F, a=1 ↔ a≠0 := by decide
  rw [binary]
  constructor
  · intro nonzero a
    by_contra disconnected
    let reaches := fun b : Fin (w+1) => EqvGen (edge hw n) 0 b
    let z := fun b : Fin (w+1) => if reaches b then (0:F) else 1
    have root : reaches 0 := EqvGen.refl _
    have hz : z 0=0 := by simp [z,root]
    have ha : z a=1 := by simp [z,reaches,disconnected]
    have edge_eq (b c : Fin (w+1)) (h : edge hw n b c) : z b=z c := by
      have p := EqvGen.rel _ _ h
      have eq : reaches b ↔ reaches c :=
        ⟨fun e => EqvGen.trans _ _ _ e p,fun e => EqvGen.trans _ _ _ e (EqvGen.symm _ _ p)⟩
      simp only [z,eq]
    apply nonzero
    apply (singular_iff hw n).mpr
    refine ⟨seedOf z,?_,(respects_iff hw n _).mpr ?_⟩
    · intro zero
      have e := read_seedOf hw z hz a
      rw [zero,ha] at e
      simpa [vertexValue,potential,seedValue] using e
    · intro b c e
      rw [read_seedOf hw z hz,read_seedOf hw z hz]
      exact edge_eq _ _ e
  · intro connected determinant
    obtain ⟨y,ne,hy⟩ := (singular_iff hw n).mp determinant
    apply ne
    funext i
    have all (a : Fin (w+1)) : vertexValue y a=0 :=
      (constant_on_paths _ ((respects_iff hw n _).mp hy) (connected a)).symm.trans (zero_vertex hw y)
    have e := at_vertices hw y (w+i.val)
    rw [extend_seed hw,all,all,add_zero] at e
    exact e

end BandwidthParityGeneral
