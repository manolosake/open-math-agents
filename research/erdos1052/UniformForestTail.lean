import research.erdos1052.PrimeWindow

/-!
# A forest tail bound uniform in the support size

When every remaining prime is at least 2^K−1, each unused core factor
has bounded charge and all Mersenne terminals share a geometric bound.
The estimate tends to one for every fixed residual numerator P.
-/

namespace Erdos1052.ForcedCore

private theorem weighted_slots (w : ℕ → ℚ) (g : ℚ) (hg : 0 ≤ g)
    (hw : ∀ q, 0 ≤ w q) (cap : ∀ q, w q*g ≤ 1) (l : List ℕ) :
    (l.map w).prod*g^l.length ≤ 1 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      _ = (w q*g)*((l.map w).prod*g^l.length) := by ring
      _ ≤ 1*1 := mul_le_mul (cap q) ih
        (mul_nonneg (List.prod_nonneg (by simpa using fun p (_ : p ∈ l) => hw p)) (pow_nonneg hg _))
        (by norm_num)
      _ = 1 := by ring

theorem uniform_forest_tail {a P K : ℕ} {T : Finset ℕ} (hP : 0<P)
    (pr : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2) (hdiv : shifts T ∣ 2^a*P*supportProd T)
    (h4 : 4 < 2^K) (large : ∀ q ∈ T, 2^K ≤ 1+q) :
    (∏ q ∈ T, abundance q)*(1-(2*(P.primeFactorsList.length:ℚ)+4)/(2:ℚ)^K) ≤ 1 := by
  classical
  let d := (2:ℚ)^K
  let g := 1-2/d
  let u := 1/g
  let w (q : ℕ) := min (potential q) u
  have hd : (4:ℚ) < d := by dsimp only [d]; exact_mod_cast h4
  have hd0 : 0<d := by linarith
  have h2 : 2/d < 1 := by apply (div_lt_iff₀ hd0).mpr; linarith
  have hg : 0<g := by dsimp [g]; linarith
  have hg1 : g ≤ 1 := sub_le_self _ (by positivity)
  have hu : 1 ≤ u := (le_div_iff₀ hg).mpr (by simpa using hg1)
  have hw (q : ℕ) : 1 ≤ w q := le_min (potential_ge_one _) hu
  have hw2 : w 2 = 1 := le_antisymm (min_le_left _ _) (hw 2)
  have apos (q : ℕ) : 0 ≤ abundance q := by unfold abundance; positivity
  have htail : 0 ≤ 1-4/d := by
    have := (div_le_iff₀ hd0).mpr (show (4:ℚ) ≤ 1*d by linarith)
    linarith
  have hgd : g*d = d-2 := by dsimp [g]; field_simp
  have charge (q : ℕ) (hq : q ∈ T) : abundance q*w q ≤ terminalFactor q := by
    have pq := pr q hq
    have q2 : 2<q := by have h := pq.1.two_le; have h' := pq.2; omega
    rw [← charge_eq q2]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) (apos q)
  have hchild (q : ℕ) (hq : q ∈ T) (r : ℕ) (rp : r.Prime) (ro : r ≠ 2) (hr : r ∣ 1+q) :
      abundance q*w q ≤ w r := by
    have pq := pr q hq
    have q2 : 2<q := by have h := pq.1.two_le; have h' := pq.2; omega
    have r2 : 2<r := by have h := rp.two_le; omega
    refine le_min ?_ ((charge q hq).trans ?_)
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (apos q)).trans
        (charge_le_at_floor q2 r2 (child_size pq.1 pq.2 rp ro hr))
    · apply (le_div_iff₀ hg).mpr
      apply (le_of_mul_le_mul_right · hd0)
      rw [mul_assoc, hgd, one_mul, terminalFactor, div_mul_eq_mul_div]
      have qreal : (2:ℚ)<q := by exact_mod_cast q2
      have hl : d ≤ 1+(q:ℚ) := by dsimp only [d]; exact_mod_cast large q hq
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith
  have nonterm (q : ℕ) (hq : q ∈ T) (hn : ¬∃ k : ℕ, 1+q=2^k) :
      abundance q*w q ≤ primeWeightProduct w (1+q) := by
    obtain ⟨r,rp,ro,rr⟩ := odd_factor_of_shift hn
    exact ((hchild q hq r rp ro rr).trans_eq (primeWeightProduct.prime w rp).symm).trans
      (primeWeightProduct.mono_dvd w hw (by omega) rr)
  have hmain := weighted_residual_majorant w hw hw2 hP.ne' pr hdiv nonterm
  let N := P.primeFactorsList.length
  let Z := ∏ q ∈ terminalSet T, (abundance q*w q)
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun q _ => mul_nonneg (apos q) (zero_le_one.trans (hw q))
  have ht := terminal_cutoff_product (terminalSet T) K
    (fun q h => (pr q (mem_terminalSet.mp h).1).1) (fun _ h => (mem_terminalSet.mp h).2)
    (fun q h => large q (mem_terminalSet.mp h).1)
  have hprod : Z ≤ ∏ q ∈ terminalSet T, terminalFactor q := by
    apply Finset.prod_le_prod (fun q _ => mul_nonneg (apos q) (zero_le_one.trans (hw q)))
    exact fun q h => charge q (mem_terminalSet.mp h).1
  have hterm : Z*(1-4/d) ≤ 1 := (mul_le_mul_of_nonneg_right hprod htail).trans ht
  have hslot : primeWeightProduct w P*g^N ≤ 1 := weighted_slots w g hg.le
    (fun q => zero_le_one.trans (hw q)) (fun q => (le_div_iff₀ hg).mp (min_le_right ..)) _
  have hall : (∏ q ∈ T, abundance q)*(g^N*(1-4/d)) ≤ 1 := calc
    _ ≤ (primeWeightProduct w P*Z)*(g^N*(1-4/d)) :=
      mul_le_mul_of_nonneg_right hmain (mul_nonneg (pow_nonneg hg.le _) htail)
    _ = (primeWeightProduct w P*g^N)*(Z*(1-4/d)) := by ring
    _ ≤ 1*1 := mul_le_mul hslot hterm (mul_nonneg hZ htail) (by norm_num)
    _ = 1 := by ring
  have hbern : 1-(N:ℚ)*(2/d) ≤ g^N := by
    have h := one_add_mul_le_pow (a := -(2/d)) (by linarith : -(2:ℚ) ≤ -(2/d)) N
    simpa only [g, sub_eq_add_neg, mul_neg] using h
  have hlow : 1-(2*(N:ℚ)+4)/d ≤ g^N*(1-4/d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hbern htail)
    have hcross : 0 ≤ (N:ℚ)*(2/d)*(4/d) := by positivity
    ring_nf at hcross ⊢
    linarith
  exact (mul_le_mul_of_nonneg_left hlow (Finset.prod_nonneg fun q _ => apos q)).trans hall

end Erdos1052.ForcedCore
