import research.erdos1052.TrillionExclusion

/-!
# A finite multiplicative bound for a residual unitary-perfect support

An odd prime r carries potential r/(r−1). For a nonterminal parent q and
a child r with 2r ≤ q+1, the parent's abundancy times its own potential is
at most the child's potential. Prime-factor multiplicities account for every
unused core slot, without having to decompose the forest into chains.

The Mersenne-chain product estimate for squarefree odd parts is due to
S. W. Graham (1989), https://www.fq.math.ca/Scanned/27-5/graham.pdf.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

def potential (p : ℕ) : ℚ := if 2 < p then (p:ℚ)/((p:ℚ)-1) else 1

def factorWeight (n : ℕ) : ℚ := (n.primeFactorsList.map potential).prod

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem factorWeight_ge_one (n : ℕ) : 1 ≤ factorWeight n := by
  unfold factorWeight
  induction n.primeFactorsList with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (potential_ge_one p) ih

theorem factorWeight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    factorWeight (x*y) = factorWeight x * factorWeight y := by
  have h := ((Nat.perm_primeFactorsList_mul hx hy).map potential).prod_eq
  simpa [factorWeight] using h

theorem factorWeight_dvd {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    factorWeight x ≤ factorWeight y := by
  obtain ⟨k,rfl⟩ := hd
  rw [factorWeight_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_mul_of_one_le_right (zero_le_one.trans (factorWeight_ge_one x)) (factorWeight_ge_one k)

theorem factorWeight_prime {p : ℕ} (hp : Nat.Prime p) : factorWeight p = potential p := by
  simp [factorWeight, Nat.primeFactorsList_prime hp]

theorem factorWeight_two_pow (a : ℕ) : factorWeight (2^a) = 1 := by
  simp [factorWeight, Nat.prime_two.primeFactorsList_pow, potential]

private theorem factorWeight_prod (T : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ q ∈ T, 0 < f q) :
    factorWeight (∏ q ∈ T, f q) = ∏ q ∈ T, factorWeight (f q) := by
  induction T using Finset.induction_on with
  | empty => simp [factorWeight]
  | @insert q T hq ih =>
    have hpos (p : ℕ) (h : p ∈ T) := hp p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hq, Finset.prod_insert hq,
      factorWeight_mul (hp q (Finset.mem_insert_self ..)).ne' (Finset.prod_pos hpos).ne', ih hpos]

private theorem charge_eq {q : ℕ} (h : 2 < q) :
    abundance q * potential q = terminalFactor q := by
  have hq : (2:ℚ) < q := by exact_mod_cast h
  simp only [abundance, potential, if_pos h, terminalFactor]
  field_simp

private theorem nonterminal_charge {q : ℕ} (pr : Nat.Prime q) (h2 : q ≠ 2)
    (hf : ¬∃ k : ℕ, 1+q=2^k) : abundance q * potential q ≤ factorWeight (1+q) := by
  obtain ⟨r, hr, hr2, hd⟩ := odd_factor_of_shift hf
  have hq := pr.two_le
  have hpr := hr.two_le
  have q2 : 2 < q := by omega
  have r2 : 2 < r := by omega
  have qpos : (2:ℚ) < q := by exact_mod_cast q2
  have rpos : (2:ℚ) < r := by exact_mod_cast r2
  have hsize : 2*(r:ℚ) ≤ 1+q := by exact_mod_cast child_size pr h2 hr hr2 hd
  calc
    _ = terminalFactor q := charge_eq q2
    _ ≤ potential r := by
      simp only [terminalFactor, potential, if_pos r2]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    _ = factorWeight r := (factorWeight_prime hr).symm
    _ ≤ _ := factorWeight_dvd (by omega) hd

noncomputable def terminalSet (T : Finset ℕ) : Finset ℕ := by
  classical
  exact T.filter fun q => ∃ k : ℕ, 1+q=2^k

theorem mem_terminalSet {T : Finset ℕ} {q : ℕ} :
    q ∈ terminalSet T ↔ q ∈ T ∧ ∃ k : ℕ, 1+q=2^k := by
  classical
  simp [terminalSet]

/-- A bound for any residual divisor C, with all its prime powers counted.
Only the actual Mersenne terminals of T enter the product. -/
theorem residual_product_majorant {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0)
    (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T) :
    (∏ q ∈ T, abundance q) ≤ factorWeight C *
      ∏ q ∈ terminalSet T, terminalFactor q := by
  classical
  let W := ∏ q ∈ T, potential q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (potential_ge_one q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, terminalFactor q
  have hz : 0 ≤ Z := by
    apply Finset.prod_nonneg
    intro q hq
    have hq2 := (hp q (Finset.mem_filter.mp hq).1).1.two_le
    have hl : (2:ℚ) ≤ q := by exact_mod_cast hq2
    exact div_nonneg (by positivity) (by linarith)
  have point (q : ℕ) (hq : q ∈ T) :
      abundance q * potential q ≤ factorWeight (1+q) *
        (if (∃ k : ℕ, 1+q = 2^k) then terminalFactor q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf, charge_eq (by have h := (hp q hq).1.two_le; have h' := (hp q hq).2; omega)]
      have hle := factorWeight_ge_one (1+q)
      have hq2 : (2:ℚ) ≤ q := by exact_mod_cast (hp q hq).1.two_le
      exact le_mul_of_one_le_left (div_nonneg (by positivity) (by linarith)) hle
    · simpa [hf] using nonterminal_charge (hp q hq).1 (hp q hq).2 hf
  have hpoint := Finset.prod_le_prod (s := T)
    (f := fun q => abundance q*potential q)
    (fun q hq => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (potential_ge_one q))) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := factorWeight_prod T (fun q => 1+q) (by intros; omega)
  have hsup := factorWeight_prod T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : factorWeight (supportProd T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => factorWeight_prime (hp q hq).1
  have hn : supportProd T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := factorWeight_dvd (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [factorWeight_mul (mul_ne_zero (by positivity) hc) hn, factorWeight_mul (by positivity) hc,
    factorWeight_two_pow, one_mul, hpr] at upper
  change (∏ q ∈ T, abundance q)*W ≤ (∏ q ∈ T, factorWeight (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, abundance q)*W ≤ (factorWeight C*Z)*W := by
    simpa only [mul_right_comm (factorWeight C) W Z] using final
  exact (le_of_mul_le_mul_right hcancel hW)

end Erdos1052.ForcedCore
