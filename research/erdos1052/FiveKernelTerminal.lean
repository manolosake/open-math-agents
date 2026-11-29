import research.erdos1052.FiveKernelRootProduct
import research.erdos1052.FiveKernelSource

/-!
# A bound in the large-source case with a terminal factor 13

The hypotheses concern the prime factors of the original unitary-perfect
integer. The estimate needs none of the additional sieves on the exponents.
-/

namespace Erdos1052.ForcedCore

theorem five_kernel_terminal13_bound {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (e_min : 41 ≤ n.factorization 5) (terminal : n.factorization 5 % 4 = 2)
    (large : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q+1 → 5000 ≤ q) :
    padicValNat 2 n ≤ 19 := by
  by_contra! h
  obtain ⟨L,prime,leaf,lower⟩ := five_kernel_terminal13_leaf_lower perfect repeated
    (by omega) e_min terminal large
  have upper := five_kernel_root_product_bound L prime leaf
  have contradiction : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ _ := mul_le_mul_of_nonneg_left upper
      (by positivity : (0:ℚ) ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41))
    _ = (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
        fiveRootRectangle/(1-fiveRootTailLoss) := by ring
    _ < 2 := five_large_source_numeric_gap
  exact (lt_irrefl _ contradiction)

end Erdos1052.ForcedCore
