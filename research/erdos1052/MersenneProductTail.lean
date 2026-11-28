import research.erdos1052.MultiplicativeForest

/-!
# Explicit tail for Mersenne terminal factors

For q = 2^k−1 the reciprocal of the terminal factor is 1−2^(1−k).
All primes of this form with k<10 belong to the four-element small set.
The sum of 2^(1−k) over the remaining exponents is at most 1/256.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

def smallMersennes : Finset ℕ := {3, 7, 31, 127}

private def loss (q : ℕ) : ℚ := 2/((q:ℚ)+1)

private theorem small_exponent {q k : ℕ} (hp : q.Prime) (he : 1+q=2^k)
    (hnot : q ∉ smallMersennes) : 10 ≤ k := by
  have hq := hp.two_le
  have h15 : q ≠ 15 := fun h => (by norm_num : ¬ Nat.Prime 15) (h ▸ hp)
  have h63 : q ≠ 63 := fun h => (by norm_num : ¬ Nat.Prime 63) (h ▸ hp)
  have h255 : q ≠ 255 := fun h => (by norm_num : ¬ Nat.Prime 255) (h ▸ hp)
  have h511 : q ≠ 511 := fun h => (by norm_num : ¬ Nat.Prime 511) (h ▸ hp)
  simp [smallMersennes] at hnot
  by_contra! hn
  interval_cases k <;> norm_num at he <;> omega

private theorem loss_sum (L : Finset ℕ) (K : ℕ)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q=2^k) (large : ∀ q ∈ L, 2^K ≤ 1+q) :
    (∑ q ∈ L, loss q) ≤ 4/(2:ℚ)^K := by
  classical
  let exp (q : ℕ) := if h : q ∈ L then Classical.choose (form q h) else 0
  have eqn (q : ℕ) (hq : q ∈ L) : 1+q=2^(exp q) := by
    simpa [exp, hq] using Classical.choose_spec (form q hq)
  have ge (q : ℕ) (hq : q ∈ L) : K ≤ exp q := by
    by_contra! ht
    have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) ht
    have he := eqn q hq
    have hl := large q hq
    omega
  let f (q : ℕ) := exp q - K
  have inj : Set.InjOn f (L : Set ℕ) := by
    intro q hq r hr h
    have h₁ := ge q hq
    have h₂ := ge r hr
    have he : exp q = exp r := by dsimp [f] at h; omega
    have hq' := eqn q hq
    have hr' := eqn r hr
    rw [he] at hq'
    omega
  have val (q : ℕ) (hq : q ∈ L) : loss q = (2/(2:ℚ)^K)*(1/2 : ℚ)^(f q) := by
    have he : (q:ℚ)+1 = (2:ℚ)^(exp q) := by
      rw [add_comm]
      exact_mod_cast eqn q hq
    have hk : exp q = K + f q := by have h := ge q hq; dsimp [f]; omega
    rw [loss, he, hk, pow_add, div_pow, one_pow]
    field_simp
  calc
    _ = ∑ q ∈ L, (2/(2:ℚ)^K)*(1/2 : ℚ)^(f q) := Finset.sum_congr rfl val
    _ = (2/(2:ℚ)^K)*∑ k ∈ L.image f, (1/2 : ℚ)^k := by rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ (2/(2:ℚ)^K)*2 := mul_le_mul_of_nonneg_left (finite_geometric (L.image f)) (by positivity)
    _ = _ := by ring

private theorem complement_product (L : Finset ℕ) (hpos : ∀ q ∈ L, 2 ≤ q) :
    1 - ∑ q ∈ L, loss q ≤ ∏ q ∈ L, (1-loss q) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast hpos q (Finset.mem_insert_self ..)
    have hv : 0 ≤ loss q := by unfold loss; positivity
    have hu : loss q ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hs : 0 ≤ ∑ p ∈ T, loss p := Finset.sum_nonneg fun p _ => by unfold loss; positivity
    have ht := ih (fun p h => hpos p (Finset.mem_insert_of_mem h))
    have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu)
    nlinarith [mul_nonneg hv hs]

/-- For terminal primes above a binary cutoff, this bound tends to one
independently of the cardinality of the support. -/
theorem terminal_cutoff_product (L : Finset ℕ) (K : ℕ) (pr : ∀ q ∈ L, Nat.Prime q)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q=2^k) (large : ∀ q ∈ L, 2^K ≤ 1+q) :
    (∏ q ∈ L, terminalFactor q)*(1-4/(2:ℚ)^K) ≤ 1 := by
  have hsum := loss_sum L K form large
  have hprod := complement_product L (fun q hq => (pr q hq).two_le)
  have hlow : 1-4/(2:ℚ)^K ≤ ∏ q ∈ L, (1-loss q) := by linarith
  have hpos (q : ℕ) (hq : q ∈ L) : 0 ≤ terminalFactor q := by
    have hn : (2:ℚ) ≤ q := by exact_mod_cast (pr q hq).two_le
    exact div_nonneg (by positivity) (by linarith)
  have heq : (∏ q ∈ L, terminalFactor q)*(∏ q ∈ L, (1-loss q)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro q hq
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast (pr q hq).two_le
    unfold terminalFactor loss
    field_simp [show (q:ℚ)-1 ≠ 0 by linarith, show (q:ℚ)+1 ≠ 0 by linarith]
    ring
  have h := mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg hpos)
  rwa [heq] at h

theorem large_terminal_product (L : Finset ℕ) (pr : ∀ q ∈ L, Nat.Prime q)
    (form : ∀ q ∈ L, ∃ k : ℕ, 1+q=2^k) (large : ∀ q ∈ L, q ∉ smallMersennes) :
    (∏ q ∈ L, terminalFactor q) ≤ 256/255 := by
  have h := terminal_cutoff_product L 10 pr form (by
    intro q hq
    obtain ⟨k,hk⟩ := form q hq
    rw [hk]
    exact Nat.pow_le_pow_right (by decide) (small_exponent (pr q hq) hk (large q hq)))
  norm_num at h
  linarith

/-- A finite restriction on the four small primes gives an explicit bound
for all terminal factors, independent of the size of the support. -/
theorem terminal_product_bound {T A : Finset ℕ} (pr : ∀ q ∈ T, Nat.Prime q)
    (ha : ∀ q ∈ A, 2 ≤ q) (hcover : ∀ q ∈ T, q ∈ smallMersennes → q ∈ A) :
    (∏ q ∈ terminalSet T, terminalFactor q) ≤ (256/255 : ℚ)*∏ q ∈ A, terminalFactor q := by
  classical
  let L := terminalSet T
  let B := L ∩ smallMersennes
  have hBL : B ⊆ L := Finset.inter_subset_left
  have sub : B ⊆ A := fun q h => hcover q (mem_terminalSet.mp (Finset.mem_inter.mp h).1).1
    (Finset.mem_inter.mp h).2
  have one (q : ℕ) (hq : q ∈ A) : 1 ≤ terminalFactor q := by
    have hn : (2:ℚ) ≤ q := by exact_mod_cast ha q hq
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hsm : (∏ q ∈ B, terminalFactor q) ≤ ∏ q ∈ A, terminalFactor q :=
    Finset.prod_le_prod_of_subset_of_one_le sub
      (fun q hq => zero_le_one.trans (one q (sub hq))) (fun q hq _ => one q hq)
  have hbig := large_terminal_product (L \ B)
    (fun q h => pr q (mem_terminalSet.mp (Finset.mem_sdiff.mp h).1).1)
    (fun _ h => (mem_terminalSet.mp (Finset.mem_sdiff.mp h).1).2)
    (fun _ h hm => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,hm⟩))
  have hpos : 0 ≤ ∏ q ∈ B, terminalFactor q :=
    Finset.prod_nonneg fun q h => zero_le_one.trans (one q (sub h))
  change (∏ q ∈ L, terminalFactor q) ≤ _
  rw [← Finset.prod_sdiff (f := terminalFactor) hBL]
  exact mul_le_mul hbig hsm hpos (by norm_num)

end Erdos1052.ForcedCore
