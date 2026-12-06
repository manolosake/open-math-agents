import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CapacidadOptica.ReceptoresCompatibles

theorem presupuesto_por_celda {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) :
    (∑ i, if q i = 0 then 0 else q i * (p i / q i)) ≤ 1 := by
  classical
  calc
    (∑ i, if q i = 0 then 0 else q i * (p i / q i)) =
        ∑ i, if q i = 0 then 0 else p i := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : q i = 0
      · simp [h]
      · simp only [if_neg h]
        field_simp [h]
    _ ≤ ∑ i, p i := by
      apply Finset.sum_le_sum
      intro i hi
      split
      · exact hp i
      · exact le_rfl
    _ = 1 := hn

theorem renormalizacion (k m x p : ℝ)
    (hk : 0 < k) (hm : 0 < m) (hx : 0 < x) (hxp : x ≤ p) :
    1 / m ≤ (1 / (k * x)) * (k / m * p) := by
  have eqv : (1 / (k*x)) * (k/m*p) = p/(m*x) := by
    field_simp [ne_of_gt hk, ne_of_gt hm, ne_of_gt hx]
    ring
  rw [eqv, div_le_div_iff₀ hm (mul_pos hm hx)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hxp (le_of_lt hm)

end CapacidadOptica.ReceptoresCompatibles
