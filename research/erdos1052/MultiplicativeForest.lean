import research.erdos1052.TrillionExclusion
import research.erdos1052.PrimeWeightProduct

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

def factorWeight (n : ℕ) : ℚ := primeWeightProduct potential n

def abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q

def terminalFactor (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

theorem potential_ge_one (p : ℕ) : 1 ≤ potential p := by
  unfold potential
  split
  · have hx : 2 < (p:ℚ) := by exact_mod_cast (show 2 < p by assumption)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  · rfl

theorem factorWeight_ge_one (n : ℕ) : 1 ≤ factorWeight n :=
  primeWeightProduct.ge_one potential potential_ge_one n

theorem factorWeight_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    factorWeight (x*y) = factorWeight x * factorWeight y :=
  primeWeightProduct.mul potential hx hy

theorem factorWeight_dvd {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    factorWeight x ≤ factorWeight y :=
  primeWeightProduct.mono_dvd potential potential_ge_one hy hd

theorem factorWeight_prime {p : ℕ} (hp : Nat.Prime p) : factorWeight p = potential p :=
  primeWeightProduct.prime potential hp

theorem factorWeight_two_pow (a : ℕ) : factorWeight (2^a) = 1 :=
  primeWeightProduct.two_pow potential (by decide) a

theorem charge_eq {q : ℕ} (h : 2 < q) :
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

/-- Any prime potential compatible with the nonterminal shifts gives a residual bound.
The weights of the Mersenne terminals are counted separately. -/
theorem weighted_residual_majorant (w : ℕ → ℚ) (hw : ∀ n, 1 ≤ w n) (hw2 : w 2 = 1)
    {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T)
    (hnon : ∀ q ∈ T, (¬∃ k : ℕ, 1+q = 2^k) →
      abundance q*w q ≤ primeWeightProduct w (1+q)) :
    (∏ q ∈ T, abundance q) ≤ primeWeightProduct w C *
      ∏ q ∈ terminalSet T, (abundance q*w q) := by
  classical
  let W := ∏ q ∈ T, w q
  have hW : 0 < W := Finset.prod_pos fun q _ => zero_lt_one.trans_le (hw q)
  let L := T.filter fun q => ∃ k : ℕ, 1+q=2^k
  let Z := ∏ q ∈ L, (abundance q*w q)
  have pos (q : ℕ) : 0 ≤ abundance q*w q :=
    mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (hw q))
  have hz : 0 ≤ Z := Finset.prod_nonneg fun q _ => pos q
  have point (q : ℕ) (hq : q ∈ T) :
      abundance q*w q ≤ primeWeightProduct w (1+q) *
        (if (∃ k : ℕ, 1+q=2^k) then abundance q*w q else 1) := by
    by_cases hf : ∃ k : ℕ, 1+q=2^k
    · rw [if_pos hf]
      exact le_mul_of_one_le_left (pos q) (primeWeightProduct.ge_one w hw _)
    · simpa [hf] using hnon q hq hf
  have hpoint := Finset.prod_le_prod (s := T) (fun q _ => pos q) point
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Finset.prod_filter] at hpoint
  have hsh := primeWeightProduct.prod w T (fun q => 1+q) (by intros; omega)
  have hsup := primeWeightProduct.prod w T (fun q => q) (fun q hq => (hp q hq).1.pos)
  have hpr : primeWeightProduct w (supportProd T) = W := by
    refine hsup.trans (Finset.prod_congr rfl ?_)
    exact fun q hq => primeWeightProduct.prime w (hp q hq).1
  have hn : supportProd T ≠ 0 := (Finset.prod_pos fun q hq => (hp q hq).1.pos).ne'
  have upper := primeWeightProduct.mono_dvd w hw (mul_ne_zero (mul_ne_zero (by positivity) hc) hn) hd
  rw [primeWeightProduct.mul w (mul_ne_zero (by positivity) hc) hn, primeWeightProduct.mul w (by positivity) hc,
    primeWeightProduct.two_pow w hw2, one_mul, hpr] at upper
  change (∏ q ∈ T, abundance q)*W ≤ (∏ q ∈ T, primeWeightProduct w (1+q))*Z at hpoint
  rw [← hsh] at hpoint
  have final := hpoint.trans (mul_le_mul_of_nonneg_right upper hz)
  have hcancel : (∏ q ∈ T, abundance q)*W ≤ (primeWeightProduct w C*Z)*W := by
    simpa only [mul_right_comm (primeWeightProduct w C) W Z] using final
  exact le_of_mul_le_mul_right hcancel hW

/-- A bound for any residual divisor C, with all its prime powers counted.
Only the actual Mersenne terminals of T enter the product. -/
theorem residual_product_majorant {a C : ℕ} {T : Finset ℕ} (hc : C ≠ 0)
    (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (hd : shifts T ∣ 2^a*C*supportProd T) :
    (∏ q ∈ T, abundance q) ≤ factorWeight C *
      ∏ q ∈ terminalSet T, terminalFactor q := by
  have h := weighted_residual_majorant potential potential_ge_one (by decide) hc hp hd
    (fun q hq => nonterminal_charge (hp q hq).1 (hp q hq).2)
  refine h.trans_eq (congrArg (fun z : ℚ => factorWeight C*z) (Finset.prod_congr rfl ?_))
  intro q hq
  have hm := hp q (mem_terminalSet.mp hq).1
  exact charge_eq (by have ht := hm.1.two_le; have h2 := hm.2; omega)

end Erdos1052.ForcedCore
