import research.erdos1052.FermatSeed

/-!
# A reciprocal bound for a residual shift forest

If each nonterminal prime can choose a distinct smaller child from the
residual support and one unused core factor, its reciprocal is charged to
at most two thirds of the child's reciprocal. The remaining terminals have
Mersenne form. Their exponent-indexed geometric series controls the full
abundancy product, independently of the number of primes in the support.

S. W. Graham used chains from Mersenne primes to classify the squarefree
odd-part case in *Unitary perfect numbers with squarefree odd part* (1989),
https://www.fq.math.ca/Scanned/27-5/graham.pdf. The bound below allows a
remaining odd core factor and is used for two nonsquarefree cores.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

def weight (q : ℕ) : ℚ := 1 / (q : ℚ)

private theorem finite_geometric (E : Finset ℕ) : (∑ k ∈ E, (1/2 : ℚ)^k) ≤ 2 := by
  let n := E.sup id + 1
  have sub : E ⊆ Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
  have sum_eq (j : ℕ) : (∑ k ∈ Finset.range j, (1/2 : ℚ)^k) = 2 - 2*(1/2 : ℚ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1/2 : ℚ)^k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ _ := by
      rw [sum_eq]
      have h : 0 ≤ (1/2 : ℚ)^n := by positivity
      linarith

/-- The small Mersenne primes 3 and 7 are absent. Every other terminal
has exponent at least five, and each such exponent occurs at most once. -/
theorem terminal_tail (L : Finset ℕ) (pr : ∀ q ∈ L, Nat.Prime q)
    (h3 : 3 ∉ L) (h7 : 7 ∉ L) (form : ∀ q ∈ L, ∃ k : ℕ, 1+q = 2^k) :
    (∑ q ∈ L, weight q) ≤ 3/40 := by
  classical
  let exp (q : ℕ) := if h : q ∈ L then Classical.choose (form q h) else 0
  have eqn (q : ℕ) (hq : q ∈ L) : 1+q = 2^(exp q) := by
    simpa [exp, hq] using Classical.choose_spec (form q hq)
  have ge (q : ℕ) (hq : q ∈ L) : 5 ≤ exp q := by
    have he := eqn q hq
    have hmin := (pr q hq).two_le
    have hn3 : q ≠ 3 := fun h => h3 (h ▸ hq)
    have hn7 : q ≠ 7 := fun h => h7 (h ▸ hq)
    have hn15 : q ≠ 15 := fun h => (by decide : ¬Nat.Prime 15) (h ▸ pr q hq)
    by_contra! hn
    have hn' : exp q ≤ 4 := by omega
    interval_cases hh : exp q <;> norm_num [hh] at he <;> omega
  let f (q : ℕ) := exp q - 5
  have inj : Set.InjOn f (L : Set ℕ) := by
    intro q hq r hr h
    have h₁ := ge q hq
    have h₂ := ge r hr
    have he : exp q = exp r := by dsimp [f] at h; omega
    have hq' := eqn q hq
    have hr' := eqn r hr
    rw [he] at hq'
    omega
  have point (q : ℕ) (hq : q ∈ L) : weight q ≤ (3/80 : ℚ)*(1/2 : ℚ)^(f q) := by
    have he : 1+(q : ℚ) = (2:ℚ)^(exp q) := by exact_mod_cast eqn q hq
    have he2 : exp q = 5 + f q := by have h := ge q hq; dsimp [f]; omega
    rw [he2, pow_add] at he
    norm_num1 at he
    have hpow : (1:ℚ) ≤ (2:ℚ)^(f q) := one_le_pow₀ (by norm_num)
    have hqpos : (0:ℚ) < q := by exact_mod_cast (pr q hq).pos
    rw [weight, div_pow, one_pow]
    field_simp
    nlinarith
  calc
    _ ≤ ∑ q ∈ L, (3/80 : ℚ)*(1/2 : ℚ)^(f q) := Finset.sum_le_sum point
    _ = (3/80 : ℚ)*∑ k ∈ L.image f, (1/2 : ℚ)^k := by rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ _ := by linarith [finite_geometric (L.image f)]

private theorem weighted_image {U R : Finset ℕ} {f : ℕ → ℕ}
    (into : ∀ q ∈ U, f q ∈ R) (inj : Set.InjOn f (U : Set ℕ)) :
    (∑ q ∈ U, weight (f q)) ≤ ∑ p ∈ R, weight p := by
  have sub : U.image f ⊆ R := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact into q hq
  rw [← Finset.sum_image inj]
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; unfold weight; positivity)

/-- An injective assignment of nonterminals to children with 2r ≤ q+1,
together with the Mersenne tail and one exceptional child 349, suffices. -/
theorem forest_reciprocals {T L : Finset ℕ} (hL : L ⊆ T)
    (pr : ∀ q ∈ T, Nat.Prime q) (h3 : 3 ∉ T) (h7 : 7 ∉ T) (ha : 349 ∉ T)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q = 2^k) (f : ℕ → ℕ)
    (child : ∀ q ∈ T \ L, f q ∈ insert 349 T ∧ 2*f q ≤ 1+q)
    (inj : Set.InjOn f ((T \ L : Finset ℕ) : Set ℕ)) :
    (∑ q ∈ T, weight q) ≤ 1/4 := by
  have ht := terminal_tail L (fun q hq => pr q (hL hq))
    (fun h => h3 (hL h)) (fun h => h7 (hL h)) form
  have hp (q : ℕ) (hq : q ∈ T \ L) : weight q ≤ (2/3 : ℚ)*weight (f q) := by
    obtain ⟨hin, hle⟩ := child q hq
    have hf : 2 ≤ f q := by
      rcases Finset.mem_insert.mp hin with he | hm
      · omega
      · exact (pr _ hm).two_le
    have hrel : 3*(f q) ≤ 2*q := by omega
    have hq0 : (0:ℚ) < q := by exact_mod_cast (pr q (Finset.mem_sdiff.mp hq).1).pos
    have hf0 : (0:ℚ) < f q := by exact_mod_cast (show 0 < f q by omega)
    unfold weight
    field_simp
    exact_mod_cast (show 3*f q ≤ q*2 by omega)
  have hu : (∑ q ∈ T \ L, weight q) ≤ (2/3 : ℚ)*∑ p ∈ insert 349 T, weight p := by
    calc
      _ ≤ ∑ q ∈ T \ L, (2/3 : ℚ)*weight (f q) := Finset.sum_le_sum hp
      _ = (2/3 : ℚ)*∑ q ∈ T \ L, weight (f q) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_image (fun q hq => (child q hq).1) inj) (by norm_num)
  rw [Finset.sum_insert ha] at hu
  have hs := Finset.sum_sdiff (f := weight) hL
  have hw : weight 349 = 1/349 := rfl
  rw [hw] at hu
  linarith

private theorem prod_sum_bound (T : Finset ℕ) :
    (1 - ∑ q ∈ T, weight q) * (∏ q ∈ T, (1+weight q)) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => norm_num
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq, ← mul_assoc]
    have hsum : 0 ≤ ∑ p ∈ T, weight p := Finset.sum_nonneg fun p _ => by unfold weight; positivity
    have hw : 0 ≤ weight q := by unfold weight; positivity
    have hprod : 0 ≤ ∏ p ∈ T, (1+weight p) :=
      Finset.prod_nonneg fun p _ => by unfold weight; positivity
    apply le_trans (mul_le_mul_of_nonneg_right _ hprod) ih
    nlinarith [mul_nonneg hw hsum, sq_nonneg (weight q)]

theorem shifts_le_four_thirds {T : Finset ℕ} (hpos : ∀ q ∈ T, 0 < q)
    (hs : (∑ q ∈ T, weight q) ≤ 1/4) : 3*shifts T ≤ 4*supportProd T := by
  let P := ∏ q ∈ T, (1 + weight q)
  have hP : 0 ≤ P := Finset.prod_nonneg fun q _ => by unfold weight; positivity
  have hP4 : 3*P ≤ 4 := by
    have h := prod_sum_bound T
    change (1 - ∑ q ∈ T, weight q)*P ≤ 1 at h
    have hm := mul_le_mul_of_nonneg_right (show 3/4 ≤ 1 - ∑ q ∈ T, weight q by linarith) hP
    linarith
  have eqP : P * (supportProd T : ℚ) = (shifts T : ℚ) := by
    dsimp [P, supportProd, shifts, weight]
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have h0 : (q:ℚ) ≠ 0 := by exact_mod_cast (hpos q hq).ne'
    field_simp
    ring
  have hsup : 0 ≤ (supportProd T : ℚ) := by positivity
  have h := mul_le_mul_of_nonneg_right hP4 hsup
  rw [mul_assoc, eqP] at h
  exact_mod_cast h

end Erdos1052.ForcedCore
