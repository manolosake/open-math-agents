import BandwidthRowEncode

namespace BandwidthRowSet
open Finset Matrix

variable {w n : ℕ} {s t u : Mask w}

private theorem path_ext {x y : Path w n s t} (hs : x.state=y.state) (hp : x.pick=y.pick) : x=y := by
  cases x; cases y; congr

instance path_finite : Finite (Path w n s t) :=
  Finite.of_injective (fun x : Path w n s t => (x.state,x.pick)) (fun _ _ h =>
    path_ext (congrArg Prod.fst h) (congrArg Prod.snd h))

abbrev Edge (w : ℕ) (s t : Mask w) := {k : Fin (2*w+1) // legal w s t k}

private def previous (x : Path w (n+1) s t) : Mask w := x.state (Fin.last n).castSucc

private def initial_path (x : Path w (n+1) s t) : Path w n s (previous x) where
  state j := x.state j.castSucc
  pick i := x.pick i.castSucc
  start := x.start
  finish := rfl
  step i := x.step i.castSucc

private def last_edge (x : Path w (n+1) s t) : Edge w (previous x) t :=
  ⟨x.pick (Fin.last n),by
    have h := x.step (Fin.last n)
    rw [Fin.succ_last,x.finish] at h
    exact h⟩

private def append_path (x : Path w n s u) (e : Edge w u t) : Path w (n+1) s t where
  state := Fin.snoc (α:=fun _ => Mask w) x.state t
  pick := Fin.snoc (α:=fun _ => Fin (2*w+1)) x.pick e.val
  start := by
    change Fin.snoc (α:=fun _ => Mask w) x.state t (0:Fin (n+1)).castSucc=s
    rw [Fin.snoc_castSucc,x.start]
  finish := Fin.snoc_last ..
  step i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last,Fin.snoc_last,Fin.snoc_last,Fin.snoc_castSucc,x.finish]
      exact e.property
    | cast i =>
      change legal w (Fin.snoc (α:=fun _ => Mask w) x.state t i.castSucc.castSucc)
        (Fin.snoc (α:=fun _ => Mask w) x.state t i.succ.castSucc) (Fin.snoc (α:=fun _ => Fin (2*w+1)) x.pick e.val i.castSucc)
      simpa only [Fin.snoc_castSucc] using x.step i

private noncomputable def split_path : Path w (n+1) s t ≃ ((u : Mask w) × Path w n s u × Edge w u t) := by
  let join := fun z : (u : Mask w) × Path w n s u × Edge w u t => append_path z.2.1 z.2.2
  refine (Equiv.ofBijective join ⟨?_,?_⟩).symm
  · rintro ⟨u,x,e⟩ ⟨v,y,f⟩ eq
    change append_path x e=append_path y f at eq
    have same := congrArg previous eq
    simp only [previous,append_path,Fin.snoc_castSucc,x.finish,y.finish] at same
    subst v
    have st : x.state=y.state := by
      funext i
      have h := congrArg (fun a : Path w (n+1) s t => a.state i.castSucc) eq
      simpa [append_path] using h
    have pk : x.pick=y.pick := by
      funext i
      have h := congrArg (fun a : Path w (n+1) s t => a.pick i.castSucc) eq
      simpa [append_path] using h
    have edge : e=f := by
      apply Subtype.ext
      have h := congrArg (fun a : Path w (n+1) s t => a.pick (Fin.last n)) eq
      simpa [append_path] using h
    subst f
    rw [path_ext st pk]
  · intro x
    refine ⟨⟨previous x,initial_path x,last_edge x⟩,?_⟩
    apply path_ext
    · funext j
      induction j using Fin.lastCases with
      | last => simp [join,append_path,x.finish]
      | cast j => simp [join,append_path,initial_path]
    · funext j
      induction j using Fin.lastCases with
      | last => simp [join,append_path,last_edge]
      | cast j => simp [join,append_path,initial_path]

noncomputable def matrix (w : ℕ) : Matrix (Mask w) (Mask w) ℕ := fun s t => Nat.card (Edge w s t)

theorem path_card (w n : ℕ) (s t : Mask w) : Nat.card (Path w n s t)=(matrix w ^ n) s t := by
  classical
  induction n generalizing s t with
  | zero =>
    rw [pow_zero,one_apply]
    by_cases eq : s=t
    · subst t
      have single : Subsingleton (Path w 0 s s) := ⟨fun x y => path_ext
        (funext fun i => by rw [show i=0 by apply Fin.ext; change i.val=0; have := i.isLt; omega,x.start,y.start])
        (funext fun i => Fin.elim0 i)⟩
      let z : Path w 0 s s := ⟨fun _ => s,Fin.elim0,rfl,rfl,fun i => Fin.elim0 i⟩
      have : Nonempty (Path w 0 s s) := ⟨z⟩
      simp
    · have : IsEmpty (Path w 0 s t) := ⟨fun x => eq (x.start.symm.trans (by simpa using x.finish))⟩
      simp [eq]
  | succ n ih =>
    rw [Nat.card_congr (split_path (w:=w) (n:=n) (s:=s) (t:=t)),Nat.card_sigma,pow_succ,mul_apply]
    refine sum_congr rfl fun u _ => ?_
    rw [Nat.card_prod,ih]
    rfl

theorem catalogue_entry (n : ℕ) : OMA.S_oeis_a259783.sequence n=(matrix 10^n) (boundary 10) (boundary 10) := by
  classical
  let B := (univ : Finset (Equiv.Perm (Fin n))).filter (admissible 10)
  have e : {σ : Equiv.Perm (Fin n) // admissible 10 σ} ≃ ↥B :=
    { toFun := fun p => ⟨p.val,mem_filter.mpr ⟨mem_univ _,p.property⟩⟩
      invFun := fun p => ⟨p.val,(mem_filter.mp p.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card ↥B := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      unfold OMA.S_oeis_a259783.sequence
      apply congrArg Finset.card
      ext σ
      simp [B,admissible]
    _ = Nat.card (Closed 10 n) := (Nat.card_congr ((equiv_perm 10 n).trans e)).symm
    _ = _ := path_card ..

end BandwidthRowSet
