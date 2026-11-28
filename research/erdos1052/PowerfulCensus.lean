import research.erdos1052.ForcedCore

/-!
# A complete finite enumeration of odd powerful integers up to one million

An integer is powerful if all its nonzero prime exponents are at least two.
Such an integer is a square times a cube. The checked cutoffs below enumerate
the odd square and cube factors; duplicate representations are harmless.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

def Powerful (c : ℕ) : Prop := ∀ p ∈ c.primeFactors, 2 ≤ c.factorization p

theorem powerful_iff_shape {c : ℕ} (hc : c ≠ 0) :
    Powerful c ↔ ∃ r s : ℕ, c = r ^ 2 * s ^ 3 := by
  constructor
  · intro h
    let e (p : ℕ) := c.factorization p
    let u (p : ℕ) := (e p - 3 * (e p % 2)) / 2
    let v (p : ℕ) := e p % 2
    refine ⟨∏ p ∈ c.primeFactors, p ^ u p, ∏ p ∈ c.primeFactors, p ^ v p, ?_⟩
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply (Nat.prod_primeFactors_pow_factorization hc).trans
    apply Finset.prod_congr rfl
    intro p hp
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    have he : 2 ≤ e p := h p hp
    change e p = u p * 2 + v p * 3
    dsimp [u, v]
    omega
  · rintro ⟨r, s, rfl⟩ p hp
    have hr : r ^ 2 ≠ 0 := left_ne_zero_of_mul hc
    have hs : s ^ 3 ≠ 0 := right_ne_zero_of_mul hc
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hc
        (Nat.dvd_of_mem_primeFactors hp)
    simp only [Nat.factorization_mul hr hs, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hpos ⊢
    omega

private def caps : List ℕ := [500, 96, 45, 27, 19, 14, 11, 9, 7, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def cap (j : ℕ) : ℕ := caps[j]?.getD 0

/-- For a fixed odd cube base, the first excluded odd square base already
exceeds the bound. Each of the fifty inequalities is checked by the kernel. -/
private theorem cutoffs (j : ℕ) (hj : j < 50) :
    1000000 < (2 * cap j + 1) ^ 2 * (2 * j + 1) ^ 3 := by
  have h : (List.range 50).all (fun k => decide
      (1000000 < (2 * cap k + 1) ^ 2 * (2 * k + 1) ^ 3)) = true := by decide +kernel
  simpa using List.all_eq_true.mp h j (List.mem_range.mpr hj)

def candidates : List ℕ := (List.range 50).flatMap fun j =>
  (List.range (cap j)).map (fun i => (2 * i + 1) ^ 2 * (2 * j + 1) ^ 3)

set_option maxRecDepth 32000 in
private theorem candidates_bounded :
    candidates.all (fun x => decide (x ≤ 1000000)) = true := by decide +kernel

theorem mem_candidates_iff {c : ℕ} :
    c ∈ candidates ↔ Odd c ∧ c ≤ 1000000 ∧ Powerful c := by
  constructor
  · intro hm
    have hb : c ≤ 1000000 := of_decide_eq_true (List.all_eq_true.mp candidates_bounded c hm)
    obtain ⟨j, _, i, _, rfl⟩ : ∃ j < 50, ∃ i < cap j, (2*i+1)^2*(2*j+1)^3 = c := by
      simpa only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] using hm
    have hodd : Odd ((2*i+1)^2*(2*j+1)^3) :=
      (show Odd (2*i+1) from ⟨i, rfl⟩).pow.mul (show Odd (2*j+1) from ⟨j, rfl⟩).pow
    exact ⟨hodd, hb, (powerful_iff_shape hodd.pos.ne').mpr ⟨_, _, rfl⟩⟩
  · rintro ⟨hodd, hb, hp⟩
    obtain ⟨r, s, he⟩ := (powerful_iff_shape hodd.pos.ne').mp hp
    rw [he] at hodd hb ⊢
    obtain ⟨i, rfl⟩ : Odd r := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp hodd).1
    obtain ⟨j, rfl⟩ : Odd s := (Nat.odd_pow_iff (by decide : 3 ≠ 0)).mp (Nat.odd_mul.mp hodd).2
    have hcube : (2*j+1)^3 ≤ 1000000 :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2*i+1)^2)).trans hb
    have hj : j < 50 := by
      by_contra! h
      have hbig := Nat.pow_le_pow_left (show 101 ≤ 2*j+1 by omega) 3
      norm_num at hbig
      omega
    have hi : i < cap j := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left (show 2*cap j+1 ≤ 2*i+1 by omega) 2
      exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right ((2*j+1)^3) hsq).trans hb)) (cutoffs j hj)
    simpa only [candidates, List.mem_flatMap, List.mem_map, List.mem_range] using
      (show ∃ k < 50, ∃ l < cap k, (2*l+1)^2*(2*k+1)^3 = (2*i+1)^2*(2*j+1)^3 from
        ⟨j, hj, i, hi, rfl⟩)

/-- Exact bit-set encoding for comparing finite sets with repeated entries. -/
def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| bits xs

theorem bits_spec (xs : List ℕ) (p : ℕ) : (bits xs).testBit p = true ↔ p ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [ih, eq_comm]

end Erdos1052.ForcedCore
