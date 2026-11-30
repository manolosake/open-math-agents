import BandwidthDigits

namespace BandwidthDigits
open Polynomial Finset

theorem decode_small {b n x a : ℕ} (h : ∀ i, digit b x i ≤ a) (k : ℕ) :
    (decode b n x).coeff k ≤ a := by
  by_cases hk : k<n
  · rw [show (decode b n x).coeff k=digit b x k from
      ofFn_coeff_eq_val_of_lt (fun j : Fin n => digit b x j.val) hk]
    exact h k
  · rw [show (decode b n x).coeff k=0 from ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    exact Nat.zero_le _

/-- A convolution uses at most the length of its first factor many summands at any degree. -/
theorem product_bound (p q : ℕ[X]) {N a b : ℕ} (deg : p.natDegree < N)
    (hp : ∀ j, p.coeff j ≤ a) (hq : ∀ j, q.coeff j ≤ b) (k : ℕ) :
    (p*q).coeff k ≤ N*(a*b) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  let t := (range (k+1)).filter fun j => j<N
  have sub : t ⊆ range N := fun j hj => mem_range.mpr (mem_filter.mp hj).2
  calc
    _ ≤ ∑ j ∈ range (k+1), if j<N then a*b else 0 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j<N
      · simp only [hj,if_true]; exact Nat.mul_le_mul (hp _) (hq _)
      · simp only [hj,if_false,coeff_eq_zero_of_natDegree_lt (deg.trans_le (Nat.le_of_not_gt hj)),zero_mul,le_refl]
    _ = ∑ _j ∈ t, a*b := by
      unfold t
      exact (Finset.sum_filter (fun j : ℕ => j<N) (fun _ => a*b)).symm
    _ = t.card * (a*b) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa using card_le_card sub)

theorem digit_mod_prefix {b x L i : ℕ} (hi : i<L) :
    digit b (x % b^L) i = digit b x i := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show i+1≤L by omega)
  rw [show L=i+(j+1) by omega]
  simp only [digit,pow_add,Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa [pow_succ] using dvd_pow_self b (Nat.succ_ne_zero j)

end BandwidthDigits
