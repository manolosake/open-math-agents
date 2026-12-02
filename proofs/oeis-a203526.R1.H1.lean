import OMAReductions.R_oeis_a203526_R1

open OMA.S_oeis_a203526

-- Index zero is 2; the defining products of the sequence start at index one.
private def primes : Array ℕ := #[2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
  41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
  157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233]
private def primeAt (j : ℕ) : ℕ := primes[j]?.getD 0

set_option maxRecDepth 4096 in
private theorem primeTable : ∀ j : Fin 51,
    (primeAt j).Prime ∧ Nat.count Nat.Prime (primeAt j) = j.val := by decide +kernel

private theorem nth_eq {j : ℕ} (small : j ≤ 50) : f j = primeAt j := by
  obtain ⟨hp, hc⟩ := primeTable ⟨j, by omega⟩
  change (primeAt j).Prime at hp
  change Nat.count Nat.Prime (primeAt j) = j at hc
  have eqn := Nat.nth_count hp
  rw [hc] at eqn
  exact eqn

private def pairProduct (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (primeAt k + primeAt j)

private theorem pairProduct_eq {n : ℕ} (small : n ≤ 50) : v n = pairProduct n := by
  unfold v pairProduct
  apply Finset.prod_congr rfl
  intro k hk
  apply Finset.prod_congr rfl
  intro j hj
  have hk' := (Finset.mem_Icc.mp hk).2
  have hj' := (Finset.mem_Ico.mp hj).2
  rw [nth_eq (show k ≤ 50 by omega), nth_eq (show j ≤ 50 by omega)]

set_option maxRecDepth 4096 in
private theorem divisibilities : ∀ n : Fin 51, d n ∣ pairProduct n := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n _ hi
  rw [pairProduct_eq hi]
  exact divisibilities ⟨n, by omega⟩
