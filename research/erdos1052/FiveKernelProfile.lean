import research.erdos1052.ParentProfile

/-!
# Weight certificates for primes already supplied by an exponent seed

The balance excludes a second copy of a seeded prime from every shifted
support prime, allowing weight one there. All other rows use the finite
parent window. The specialization at 13 implements @MacChan1203's
weighted-chain approach in desk note 222744.
-/

namespace Erdos1052.ForcedCore

def seededProfileOK (seeded : Finset ℕ) (P : ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun e => decide (1 ≤ e.cap ∧ e.cap ≤ potential e.prime ∧
    (e.prime ∉ seeded → windowValue P e.width (profileWeight rows) e.prime ≤ e.cap))

def fiveProfileOK (P : ℕ → Bool) (rows : List ParentWeight) : Bool :=
  seededProfileOK {13} P rows

theorem seededProfile_bounds {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List ParentWeight}
    (h : seededProfileOK seeded P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
  unfold profileWeight
  cases he : rows.find? (fun e => e.prime == p) with
  | none => exact ⟨potential_ge_one _,le_rfl⟩
  | some e =>
    have eq : e.prime = p := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == p) he
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.1,eq ▸ hv.2.1⟩

theorem fiveProfile_bounds {P : ℕ → Bool} {rows : List ParentWeight}
    (h : fiveProfileOK P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p :=
  seededProfile_bounds (seeded := {13}) h p

theorem seededProfile_child {seeded : Finset ℕ} {P : ℕ → Bool} {rows : List ParentWeight}
    (h : seededProfileOK seeded P rows = true) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (div : r ∣ 1+q) (permitted : P q = true) (unseeded : r ∉ seeded) :
    abundance q*profileWeight rows q ≤ profileWeight rows r := by
  have lepot (x : ℕ) := (seededProfile_bounds h x).2
  cases he : rows.find? (fun e => e.prime == r) with
  | none =>
    have key : profileWeight rows r = potential r := by simp only [profileWeight,he]
    rw [key]
    apply (mul_le_mul_of_nonneg_left (lepot q) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have := pq.two_le; omega) (by have := pr.two_le; omega)
    exact child_size pq oq pr orr div
  | some e =>
    have eq : e.prime = r := by
      simpa using List.find?_some (p := fun e : ParentWeight => e.prime == r) he
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    have hb := parent_window_bound P e.width (profileWeight rows) lepot pq oq pr orr div permitted
    have key : profileWeight rows r = e.cap := by simp only [profileWeight,he]
    rw [key]
    exact hb.trans (eq ▸ hv.2.2 (fun mem => unseeded (eq ▸ mem)))

theorem fiveProfile_child {P : ℕ → Bool} {rows : List ParentWeight}
    (h : fiveProfileOK P rows = true) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (div : r ∣ 1+q) (permitted : P q = true) (no13 : ¬13 ∣ 1+q) :
    abundance q*profileWeight rows q ≤ profileWeight rows r := by
  apply seededProfile_child (seeded := {13}) h pq oq pr orr div permitted
  intro hmem
  exact no13 ((Finset.mem_singleton.mp hmem) ▸ div)

end Erdos1052.ForcedCore
