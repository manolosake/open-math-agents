import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar certificates for the Schmidt-tail, rank and preparation formulas.
    The operator inequalities, convex roofs and optical simulation are proved in the note. -/
namespace OpticalCapacity.OpticalStatePreparation

theorem binary_fidelity_complement (u v x y : ℝ)
    (hu : u^2 + v^2 = 1) (hx : x^2 + y^2 = 1) :
    1 - (u*x + v*y)^2 = (u*y - v*x)^2 := by
  calc
    _ = (u^2 + v^2)*(x^2 + y^2) - (u*x + v*y)^2 := by rw [hu, hx]; ring
    _ = _ := by ring

theorem attaining_overlap (a b x y : ℝ) :
    a*(a*x + b*y) + b*(b*x - a*y) = (a^2+b^2)*x := by ring

theorem attaining_norm (a b x y : ℝ) :
    (a*x + b*y)^2 + (b*x - a*y)^2 = (a^2+b^2)*(x^2+y^2) := by ring

theorem rank_ceiling (m photons rank : ℝ) (hb : 0 < photons) :
    m ≤ (photons+rank-1)/photons ↔ 1+photons*(m-1) ≤ rank := by
  rw [le_div_iff₀ hb]
  constructor <;> intro h <;> nlinarith

theorem ordered_resource_tails (k level vacuum weight tail : ℝ)
    (hl : 1 ≤ level) (hk : level < k) (ht : 0 < tail)
    (hm : 0 ≤ 1-vacuum-(k-1)*weight) :
    (1-vacuum)/tail ≤ (k-1)*(1-vacuum-(level-1)*weight)/(tail*(k-level)) := by
  apply (div_le_div_iff₀ ht (mul_pos ht (sub_pos.mpr hk))).2
  have hprod := mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hl)) hm
  nlinarith

#print axioms binary_fidelity_complement
#print axioms attaining_overlap
#print axioms attaining_norm
#print axioms rank_ceiling
#print axioms ordered_resource_tails

end OpticalCapacity.OpticalStatePreparation
