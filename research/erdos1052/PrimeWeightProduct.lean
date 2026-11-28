import research.erdos1052.ForcedCore

/-! Multiplicative extension of weights on primes, counting prime powers with multiplicity. -/

namespace Erdos1052.ForcedCore

def primeWeightProduct (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

variable (w : ℕ → ℚ)

theorem primeWeightProduct.ge_one (hw : ∀ n, 1 ≤ w n) (n : ℕ) : 1 ≤ primeWeightProduct w n := by
  unfold primeWeightProduct
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) ih

theorem primeWeightProduct.mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primeWeightProduct w (x*y) = primeWeightProduct w x * primeWeightProduct w y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  simpa [primeWeightProduct] using h

theorem primeWeightProduct.mono_dvd (hw : ∀ n, 1 ≤ w n) {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    primeWeightProduct w x ≤ primeWeightProduct w y := by
  obtain ⟨k,rfl⟩ := hd
  rw [primeWeightProduct.mul w (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (primeWeightProduct.ge_one w hw x)) (primeWeightProduct.ge_one w hw k)

theorem primeWeightProduct.prime {p : ℕ} (hp : Nat.Prime p) : primeWeightProduct w p = w p := by
  simp [primeWeightProduct, Nat.primeFactorsList_prime hp]

theorem primeWeightProduct.two_pow (h2 : w 2 = 1) (a : ℕ) : primeWeightProduct w (2^a) = 1 := by
  simp [primeWeightProduct, Nat.prime_two.primeFactorsList_pow, h2]

theorem primeWeightProduct.prod (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    primeWeightProduct w (∏ q ∈ T, f q) = ∏ q ∈ T, primeWeightProduct w (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [primeWeightProduct]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      primeWeightProduct.mul w (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

end Erdos1052.ForcedCore
