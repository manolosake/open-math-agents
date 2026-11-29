import research.erdos1052.FiveFixedSourceExclusion

/-!
# Conditional profile bounds for a large exceptional parent

An exceptional row may accept a shifted prime if its full weight fits the
row. This condition permits a single very large supplier at 3. It retains
the root product bounds and the finite parent windows at all other primes.
-/

namespace Erdos1052.ForcedCore

private theorem charge_eq_one_add_inv {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

theorem five_weighted_leaf_with_exceptions {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List ParentWeight}
    (checked : seededProfileOK seeded allowed rows = true) {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (exceptionPay : ∀ p ∈ P, ∀ r ∈ seeded, r ∣ 1+p →
      abundance p*profileWeight rows p ≤ profileWeight rows r) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q := by
  let β (p : ℕ) := abundance p*profileWeight rows p
  have hB (p : ℕ) (hp : p ∈ P) :
      1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := seededProfile_bounds checked p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have apos : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← charge_eq_one_add_inv (prime p hp).1.pos]
      exact le_mul_of_one_le_right apos bounds.1
    · change abundance p*profileWeight rows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 apos
  have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
      (1+1/(r:ℚ))*β p ≤ β r := by
    have d : r ∣ 1+p := by simpa only [Nat.add_comm 1 p] using div
    have step : abundance p * profileWeight rows p ≤ profileWeight rows r := by
      by_cases special : r ∈ seeded
      · exact exceptionPay p hp r special d
      · exact seededProfile_child checked (prime p hp).1 (prime p hp).2
          (prime r hr).1 (prime r hr).2 d (permitted p hp) special
    have nonneg : 0≤abundance r := by unfold abundance; positivity
    have scaled := mul_le_mul_of_nonneg_left step nonneg
    simpa only [β,charge_eq_one_add_inv (prime r hr).1.pos] using scaled
  obtain ⟨L,sub,leaves,bound⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
      (fun c cp div => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
      (fun p hp r hr div _ _ => h4 p hp r hr div)
  refine ⟨L,sub,?_,?_⟩
  · intro q hq c cp odd div
    exact Finset.mem_singleton.mp (leaves q hq c cp odd div)
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

theorem five_filtered_profile_with_exceptions {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List ParentWeight}
    (checked : seededProfileOK seeded allowed rows = true)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
      fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) < 2)
    {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (kept : ∀ p ∈ P, keep p = true)
    (exceptionPay : ∀ p ∈ P, ∀ r ∈ seeded, r ∣ 1+p →
      abundance p*profileWeight rows p ≤ profileWeight rows r) : False := by
  obtain ⟨L,sub,leaves,lower⟩ := five_weighted_leaf_with_exceptions checked prime balance permitted exceptionPay
  have upper := five_filtered_seeded_root_product_bound checked L (fun p hp => prime p (sub hp))
    (fun p hp => kept p (sub hp)) leaves
  have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds checked p).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality

end Erdos1052.ForcedCore
