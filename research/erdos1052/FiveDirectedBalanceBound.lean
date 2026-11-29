import research.erdos1052.FiveDirectedRootProduct

/-! Combining a checked directed profile with bounds on both repeated exponents. -/

namespace Erdos1052.ForcedCore

theorem five_directed_balance_excludes_sized_at {a e minA minE cut iMax jCount : ℕ} {tail : ℚ} {P special : Finset ℕ}
    {edge : ℕ → ℕ → Bool} {keep : ℕ → Bool} {rows : List ParentWeight}
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (cutMin : 2≤cut)
    (checked : directedProfileOK special edge rows = true)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^minE)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut keep rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (aMin : minA≤a) (eMin : minE≤e) (kept : ∀ p∈P,keep p=true)
    (permitted : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) → edge r p=true)
    (exception : ∀ p∈P, ∀ r∈P, r∈special → r∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows r) : False := by
  have range := directed_profile_ranges checked
  obtain ⟨L,sub,leaves,lower⟩ :=
    five_directed_weighted_leaves checked prime balance permitted exception
  have upper := five_directed_root_product_bound_at_with_tail iMax jCount cut iMin jMin cutMin tail tailBound range L
    (fun p hp => prime p (sub hp)) (fun p hp => kept p (sub hp)) leaves
  have weightPos : 0 ≤ ∏ q∈L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun q _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds range q).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have impossible : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^minE)*(∏ q∈L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) aMin)
        (coeff 5 (by norm_num) eMin) (by positivity) (by positivity)) weightPos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ impossible

theorem five_directed_balance_excludes_at {a e minA minE cut : ℕ} {P special : Finset ℕ}
    {edge : ℕ → ℕ → Bool} {keep : ℕ → Bool} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special edge rows = true)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^minE)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut keep rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (aMin : minA≤a) (eMin : minE≤e) (kept : ∀ p∈P,keep p=true)
    (permitted : ∀ p∈P, ∀ r∈P, r∣1+p →
      (∀ c : ℕ, c.Prime → c≠2 → c≠5 → c∣1+p → r≤c) → edge r p=true)
    (exception : ∀ p∈P, ∀ r∈P, r∈special → r∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows r) : False := by
  refine five_directed_balance_excludes_sized_at
    (iMax:=20) (jCount:=9) (tail:=1/(1-directedRootTailLoss))
    (by decide) (by decide) directedRootTailFactor_legacy_le cutMin checked ?_
    prime balance aMin eMin kept permitted exception
  simpa only [directedRootRectangleAt,div_eq_mul_inv,one_div,one_mul] using gap

end Erdos1052.ForcedCore
