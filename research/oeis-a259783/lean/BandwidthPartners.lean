import BandwidthLife
import BandwidthTime

namespace BandwidthOrbits
open Finset

lemma valid_ages {w n : ℕ} (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k)) :
    ∀ k ≤ n, ∀ a∈S k, a.val<k := by
  intro k
  induction k with
  | zero => simp [first]
  | succ k ih =>
    intro hk a ha
    have st := steps k (by omega)
    rcases (st.2.2 a).mp ha with z|⟨b,hb,_,ix⟩
    · omega
    · have lt := ih (by omega) b hb
      omega

def link {w : ℕ} (p q : ℕ → Option (Fin w)) (i j : ℕ) : Prop :=
  hits (q i) i j ∨ hits (p j) j i

lemma link_bounds {w : ℕ} {p q : ℕ → Option (Fin w)} {i j : ℕ} (h : link p q i j) :
    i≠j ∧ Nat.dist j i ≤ w := by
  rcases h with ⟨a,_,v⟩|⟨a,_,v⟩
  · rw [Nat.dist_eq_sub_of_le (by omega)]
    have b := a.isLt
    omega
  · rw [Nat.dist_eq_sub_of_le_right (by omega)]
    have b := a.isLt
    omega

lemma partner_unique {w n : ℕ} (hw : 0 < w) (S : ℕ → Finset (Fin w)) (p q : ℕ → Option (Fin w))
    (first : S 0=∅) (last : S n=∅) (steps : ∀ k < n, side (S k) (S (k+1)) (p k) (q k))
    (age : ∀ k < n, ∀ a, q k=some a → a.val<k) (i : Fin n) :
    ∃! j : Fin n, link p q i.val j.val := by
  classical
  let F := (range n).filter (fun j => hits (p j) j i.val)
  have audit := lifetime hw S p q first last steps i.val i.isLt
  change F.card = _ at audit
  have mem (j : ℕ) : j ∈ F ↔ j<n ∧ hits (p j) j i.val := by simp [F]
  cases choice : q i.val with
  | none =>
    have one : F.card=1 := by simpa [choice] using audit
    obtain ⟨j,hj⟩ := card_eq_one.mp one
    have inF : j∈F := by rw [hj];simp
    obtain ⟨low,witness⟩ := (mem j).mp inF
    refine ⟨⟨j,low⟩,Or.inr witness,?_⟩
    intro y hy
    rcases hy with ⟨a,ha,_⟩|hit
    · rw [choice] at ha;contradiction
    · have belongs := (mem y.val).mpr ⟨y.isLt,hit⟩
      rw [hj,mem_singleton] at belongs
      exact Fin.ext belongs
  | some a =>
    have zero : F.card=0 := by simpa [choice] using audit
    have empty := card_eq_zero.mp zero
    have aged := age i.val i.isLt a choice
    let j : Fin n := ⟨i.val-1-a.val,by have h := i.isLt;omega⟩
    have old : j.val+a.val+1=i.val := by dsimp [j];omega
    refine ⟨j,Or.inl ⟨a,choice,old⟩,?_⟩
    intro y hy
    rcases hy with ⟨b,chosen,align⟩|hit
    · rw [choice,Option.some.injEq] at chosen
      subst b
      apply Fin.ext
      omega
    · have belongs := (mem y.val).mpr ⟨y.isLt,hit⟩
      rw [empty] at belongs
      exact False.elim (notMem_empty _ belongs)

abbrev Closed (w n : ℕ) := Walk w n (empty w) (empty w)
def leftMark {w n : ℕ} (x : Closed w n) (i : ℕ) := (markAt x i).1
def rightMark {w n : ℕ} (x : Closed w n) (i : ℕ) := (markAt x i).2

theorem path_facts {w n : ℕ} (hw : 0 < w) (x : Closed w n) :
    ((∀ k < n, ∀ a, leftMark x k=some a → a.val<k) ∧
      (∀ k < n, ∀ a, rightMark x k=some a → a.val<k)) ∧
    (∀ i : Fin n, ∃! j : Fin n, link (leftMark x) (rightMark x) i.val j.val) ∧
    (∀ j : Fin n, ∃! i : Fin n, link (leftMark x) (rightMark x) i.val j.val) := by
  let A (i : ℕ) := (stateAt x i).2.1.val
  let B (i : ℕ) := (stateAt x i).2.2.val
  have A0 : A 0=∅ := congrArg (fun s : Ordered w => s.2.1.val) (initially x)
  have B0 : B 0=∅ := congrArg (fun s : Ordered w => s.2.2.val) (initially x)
  have An : A n=∅ := congrArg (fun s : Ordered w => s.2.1.val) (finallyAt x)
  have Bn : B n=∅ := congrArg (fun s : Ordered w => s.2.2.val) (finallyAt x)
  have both (i : ℕ) (hi : i<n) : side (A i) (A (i+1)) (leftMark x i) (rightMark x i) ∧
      side (B i) (B (i+1)) (rightMark x i) (leftMark x i) := by
    obtain ⟨e,he⟩ := state_step x i hi
    simpa only [A,B,leftMark,rightMark,←he] using e.property
  have aa := fun k hk => (both k hk).1
  have bb := fun k hk => (both k hk).2
  have ageA (k : ℕ) (hk : k<n) (a : Fin w) (c : leftMark x k=some a) : a.val<k :=
    valid_ages A _ _ A0 aa k hk.le a ((aa k hk).1 a c)
  have ageB (k : ℕ) (hk : k<n) (a : Fin w) (c : rightMark x k=some a) : a.val<k :=
    valid_ages B _ _ B0 bb k hk.le a ((bb k hk).1 a c)
  refine ⟨⟨ageA,ageB⟩,partner_unique hw A _ _ A0 An aa ageB,?_⟩
  intro j
  have un := partner_unique hw B _ _ B0 Bn bb ageA j
  simpa only [link,or_comm] using un

end BandwidthOrbits
