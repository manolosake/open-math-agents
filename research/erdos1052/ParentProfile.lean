import research.erdos1052.PrimeWindow

/-! A sparse table certifies improved weights using finitely many candidate parents at each entry. -/

namespace Erdos1052.ForcedCore

structure ParentWeight where
  prime : ℕ
  width : ℕ
  cap : ℚ
deriving Repr

def profileWeight (rows : List ParentWeight) (p : ℕ) : ℚ :=
  match rows.find? (fun e => e.prime == p) with
  | some e => e.cap
  | none => potential p

def profileOK (P : ℕ → Bool) (rows : List ParentWeight) : Bool :=
  rows.all fun e => decide (1 ≤ e.cap ∧ e.cap ≤ potential e.prime ∧
    windowValue P e.width (profileWeight rows) e.prime ≤ e.cap)

theorem profile_bounds {P : ℕ → Bool} {rows : List ParentWeight}
    (h : profileOK P rows = true) (p : ℕ) :
    1 ≤ profileWeight rows p ∧ profileWeight rows p ≤ potential p := by
  unfold profileWeight
  cases he : rows.find? (fun e => e.prime == p) with
  | none => exact ⟨potential_ge_one _, le_rfl⟩
  | some e =>
    have eq : e.prime = p := by
      simpa using (List.find?_some (p := fun e : ParentWeight => e.prime == p) he)
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    exact ⟨hv.1, eq ▸ hv.2.1⟩

theorem profile_child {P : ℕ → Bool} {rows : List ParentWeight} (h : profileOK P rows = true)
    {q r : ℕ} (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (hr : r ∣ 1+q) (hP : P q = true) :
    abundance q*profileWeight rows q ≤ profileWeight rows r := by
  have lepot (x : ℕ) := (profile_bounds h x).2
  cases he : rows.find? (fun e => e.prime == r) with
  | none =>
    have key : profileWeight rows r = potential r := by simp only [profileWeight, he]
    rw [key]
    apply (mul_le_mul_of_nonneg_left (lepot q) (by unfold abundance; positivity)).trans
    apply charge_le_at_floor (by have ht := pq.two_le; omega) (by have ht := pr.two_le; omega)
    exact child_size pq oq pr orr hr
  | some e =>
    have eq : e.prime = r := by
      simpa using (List.find?_some (p := fun e : ParentWeight => e.prime == r) he)
    have hv := List.all_eq_true.mp h e (List.mem_of_find?_eq_some he)
    simp only [decide_eq_true_eq] at hv
    have hb := parent_window_bound P e.width (profileWeight rows) lepot pq oq pr orr hr hP
    have key : profileWeight rows r = e.cap := by simp only [profileWeight, he]
    rw [key]
    exact hb.trans (eq ▸ hv.2.2)

end Erdos1052.ForcedCore
