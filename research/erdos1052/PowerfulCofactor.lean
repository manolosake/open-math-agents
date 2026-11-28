import research.erdos1052.SeedPath

/-!
# Enumerating powerful multiples without scanning the whole interval

If d*t is powerful, the primes occurring exactly once in t must divide d.
Their squarefree product together with a square and a cube reconstructs t.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem powerful_cofactor {d t : ℕ} (hd : d ≠ 0) (ht : t ≠ 0) (hc : Powerful (d*t)) :
    ∃ Q ⊆ d.primeFactors, ∃ r s : ℕ, t = (∏ q ∈ Q, q) * r^2 * s^3 := by
  let e (p : ℕ) := t.factorization p
  let Q := t.primeFactors.filter (fun p => e p = 1)
  let u (p : ℕ) := (e p - 3*(e p % 2))/2
  let v (p : ℕ) := if e p = 1 then 0 else e p % 2
  have hQ : Q ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpt, he⟩ := Finset.mem_filter.mp hp
    have hpc : p ∈ (d*t).primeFactors := by
      rw [Nat.primeFactors_mul hd ht]
      exact Finset.mem_union_right _ hpt
    have how := hc p hpc
    rw [Nat.factorization_mul hd ht, Finsupp.add_apply] at how
    have hprime := Nat.prime_of_mem_primeFactors hpt
    apply Nat.mem_primeFactors.mpr
    refine ⟨hprime, ?_, hd⟩
    by_contra hnd
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at how
    change t.factorization p = 1 at he
    omega
  have heQ : (∏ q ∈ Q, q) = ∏ p ∈ t.primeFactors, p^(if e p = 1 then 1 else 0) := by
    unfold Q
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases h : e p = 1 <;> simp [h]
  refine ⟨Q, hQ, ∏ p ∈ t.primeFactors, p^u p, ∏ p ∈ t.primeFactors, p^v p, ?_⟩
  rw [heQ, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply (Nat.prod_primeFactors_pow_factorization ht).trans
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  change e p = ((if e p = 1 then 1 else 0) + u p * 2) + v p * 3
  dsimp [u, v]
  split <;> omega

/-- For each odd cube base, a checked cutoff supplies all odd square bases
that can fit below one trillion. An empty row is allowed. -/
def scanBase (ok : ℕ → Bool) (M : ℕ) (caps : List ℕ) : Bool :=
  (List.range 100).all fun j =>
    let w := caps[j]?.getD 0
    decide (1000000000000 < M * (2*w+1)^2 * (2*j+1)^3) &&
      (List.range w).all (fun i => ok (M * (2*i+1)^2 * (2*j+1)^3))

theorem scanBase_sound {ok : ℕ → Bool} {M i j : ℕ} {caps : List ℕ} (hM : 151875 ≤ M)
    (hs : scanBase ok M caps = true)
    (hb : M * (2*i+1)^2 * (2*j+1)^3 ≤ 1000000000000) :
    ok (M * (2*i+1)^2 * (2*j+1)^3) = true := by
  have hj : j < 100 := by
    by_contra! h
    have hcube := Nat.pow_le_pow_left (show 201 ≤ 2*j+1 by omega) 3
    have hbase : 151875 ≤ M*(2*i+1)^2 :=
      hM.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hlarge := Nat.mul_le_mul hbase hcube
    norm_num1 at hlarge
    omega
  have hrow := List.all_eq_true.mp hs j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  let w := caps[j]?.getD 0
  have hcut : 1000000000000 < M*(2*w+1)^2*(2*j+1)^3 := hrow.1
  have hi : i < w := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left (show 2*w+1 ≤ 2*i+1 by omega) 2
    have hle := Nat.mul_le_mul_right ((2*j+1)^3) (Nat.mul_le_mul_left M hsq)
    omega
  exact List.all_eq_true.mp hrow.2 i (List.mem_range.mpr hi)

end Erdos1052.ForcedCore
