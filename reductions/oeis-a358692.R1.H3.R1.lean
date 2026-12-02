import OMAReductions.R_oeis_a358692_R1

namespace OMA.R_oeis_a358692_R1_H3_R1

open OMA.S_oeis_a358692

private lemma third_row : g 3 0 = 1 := by
  have hp : Nat.nth Nat.Prime 5 = 13 := by
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hc]
    exact Nat.nth_count (by decide : Nat.Prime 13)
  norm_num [g, s, hp]

private lemma entry_one (x z : ℤ) (hx : x = 2 * z) (hn : 0 ≤ x) (hz : z ≤ 1) :
    |x - 1| = 1 := by
  have h : z = 0 ∨ z = 1 := by omega
  rcases h with h | h <;> rw [hx, h] <;> decide

/-- The positive-index columns are twice the difference array built from half
the gaps between consecutive even-indexed primes. -/
def H1 : Prop :=
  let D : (ℕ → ℤ) → (ℕ → ℤ) := fun f j => |f (j + 1) - f j|
  let gaps : ℕ → ℤ := fun j => |s (j + 2) - s (j + 1)| / 2
  ∀ n j : ℕ, g (n + 1) (j + 1) = 2 * (D^[n] gaps) j

/-- Only the first entry of the normalized gap array is needed at depths
two and above. The exceptional initial prime 2 does not enter this array. -/
def H2 : Prop :=
  let D : (ℕ → ℤ) → (ℕ → ℤ) := fun f j => |f (j + 1) - f j|
  let gaps : ℕ → ℤ := fun j => |s (j + 2) - s (j + 1)| / 2
  ∀ k : ℕ, (D^[k + 2] gaps) 0 ≤ 1

theorem main : H1 → H2 → OMA.R_oeis_a358692_R1.H3 := by
  intro hscale hbound
  suffices h : ∀ k : ℕ, g (k + 3) 0 = 1 by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    exact h k
  intro k
  induction k with
  | zero => exact third_row
  | succ k ih =>
    change |g (k + 3) 1 - g (k + 3) 0| = 1
    rw [ih]
    exact entry_one _ _ (hscale (k + 2) 0) (abs_nonneg _) (hbound k)

end OMA.R_oeis_a358692_R1_H3_R1
