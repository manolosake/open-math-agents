import Mathlib

/-!
# Chain length and antichains in the shift forest for Erdős problem 1052

A marked edge from a prime q to a nonlargest odd prime divisor of q + 1
satisfies a square drop. The first estimate iterates such drops. In a finite
descending forest, incomparable vertices can be assigned distinct terminal
descendants. Both statements were proposed by @sobrien032 in Left to Solve
note #197620.
-/

namespace Erdos1052.ShiftForest

open Relation
open scoped Classical

/-- Iterating a square drop yields a double-exponential lower bound on the starting size. -/
theorem chain_length_budget (c u k : ℕ) (f : ℕ → ℕ) (first : (f 0)^2 ≤ u)
    (last : max 3 (c + 1) ≤ f k) (drop : ∀ i < k, (f (i + 1))^2 ≤ f i) :
    (max 3 (c + 1))^(2^(k + 1)) ≤ u := by
  have boundAt (j : ℕ) (hj : j ≤ k) : (f j)^(2^(j + 1)) ≤ u := by
    induction j with
    | zero => simpa using first
    | succ j ih =>
      calc
        _ = ((f (j + 1))^2)^(2^(j + 1)) := by
          rw [← pow_mul, pow_succ 2 (j + 1), Nat.mul_comm 2 (2^(j + 1))]
        _ ≤ (f j)^(2^(j + 1)) := Nat.pow_le_pow_left (drop j (by omega)) _
        _ ≤ u := ih (by omega)
  exact (Nat.pow_le_pow_left last _).trans (boundAt k le_rfl)

/-- The number of square drops is at most a double logarithm in the available budget. -/
theorem chain_length_le_log_log (c u k : ℕ) (f : ℕ → ℕ) (first : (f 0)^2 ≤ u)
    (last : max 3 (c + 1) ≤ f k) (drop : ∀ i < k, (f (i + 1))^2 ≤ f i) :
    k + 1 ≤ Nat.log 2 (Nat.log (max 3 (c + 1)) u) := by
  have base : 1 < max 3 (c + 1) := (by decide : 1 < 3).trans_le (le_max_left _ _)
  exact Nat.le_log_of_pow_le (by decide)
    (Nat.le_log_of_pow_le base (chain_length_budget c u k f first last drop))

private theorem path_stays {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (down : ∀ x ∈ S, ∀ y, E x y → y ∈ S ∧ y < x)
    {x t : ℕ} (hx : x ∈ S) (path : ReflTransGen E x t) : t ∈ S := by
  induction path with
  | refl => exact hx
  | tail _ edge ih => exact (down _ ih _ edge).1

/-- Two ancestors of the same vertex in a forest are comparable. -/
theorem comparable_of_common_descendant {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (down : ∀ x ∈ S, ∀ y, E x y → y ∈ S ∧ y < x)
    (unique : ∀ x ∈ S, ∀ z ∈ S, ∀ y, E x y → E z y → x = z)
    {a b t : ℕ} (ha : a ∈ S) (hb : b ∈ S) (left : ReflTransGen E a t)
    (right : ReflTransGen E b t) : ReflTransGen E a b ∨ ReflTransGen E b a := by
  induction left generalizing b with
  | refl => exact Or.inr right
  | @tail x y ax xy ih =>
    obtain rfl | ⟨z, bz, zy⟩ := right.cases_tail
    · exact Or.inl (ax.tail xy)
    · have same := unique x (path_stays down ha ax) z (path_stays down hb bz) y xy zy
      subst z
      exact ih hb bz

private theorem reaches_terminal {S : Finset ℕ} {E : ℕ → ℕ → Prop}
    (down : ∀ x ∈ S, ∀ y, E x y → y ∈ S ∧ y < x) {x : ℕ} (hx : x ∈ S) :
    ∃ t ∈ S, ReflTransGen E x t ∧ ¬ ∃ y ∈ S, E t y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases more : ∃ y ∈ S, E x y
    · obtain ⟨y, hy, hxy⟩ := more
      obtain ⟨t, ht, path, last⟩ := ih y (down x hx y hxy).2 hy
      exact ⟨t, ht, path.head hxy, last⟩
    · exact ⟨x, hx, .refl, more⟩

/-- Distinct incomparable vertices have disjoint sets of terminal descendants. -/
theorem terminal_assignment {S : Finset ℕ} (E : ℕ → ℕ → Prop)
    (down : ∀ x ∈ S, ∀ y, E x y → y ∈ S ∧ y < x)
    (unique : ∀ x ∈ S, ∀ z ∈ S, ∀ y, E x y → E z y → x = z)
    (A : Finset ℕ) (sub : A ⊆ S)
    (apart : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ReflTransGen E x y) :
    A.card ≤ (S.filter (fun x => ¬ ∃ y ∈ S, E x y)).card := by
  choose! leaf inside path terminal using fun x (hx : x ∈ A) => reaches_terminal down (sub hx)
  apply Finset.card_le_card_of_injOn leaf
  · intro x hx
    exact Finset.mem_filter.mpr ⟨inside x hx, terminal x hx⟩
  · intro x hx y hy same
    by_contra h
    have py := path y hy
    rw [← same] at py
    rcases comparable_of_common_descendant down unique (sub hx) (sub hy) (path x hx) py with xy | yx
    · exact apart x hx y hy h xy
    · exact apart y hy x hx (Ne.symm h) yx

/-- Terminals themselves attain the upper bound on the size of an antichain. -/
theorem terminals_incomparable {S : Finset ℕ} (E : ℕ → ℕ → Prop)
    (down : ∀ x ∈ S, ∀ y, E x y → y ∈ S ∧ y < x) :
    let T := S.filter (fun x => ¬ ∃ y ∈ S, E x y)
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ ReflTransGen E x y := by
  intro T x hx y _ hxy path
  obtain ⟨hS, terminal⟩ := Finset.mem_filter.mp hx
  obtain eq | ⟨z, xz, _⟩ := path.cases_head
  · exact hxy eq
  · exact terminal ⟨z, (down x hS z xz).1, xz⟩

end Erdos1052.ShiftForest
