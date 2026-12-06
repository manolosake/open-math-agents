import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar identities used in the analytic optical-filter proofs. -/

namespace OpticalCapacity.MultiphotonDistillation

noncomputable def α (x : ℝ) : ℝ := (1 - x) / 6
noncomputable def β (x : ℝ) : ℝ := (1 + 2*x) / 6
noncomputable def h (x : ℝ) : ℝ := (2 + x) / 6

theorem determinant (x b k r : ℝ) :
    (h x*k + α x*r*(b-k)) * (α x*(k+1) + h x*r*(b-k-1)) -
      (β x)^2*r*(b-k)*(k+1) =
    h x * (α x*k*(k+1) + α x*r^2*(b-k)*(b-k-1) +
      r*(h x*k*(b-k-1) - x/2*(b-k)*(k+1))) := by
  unfold α β h
  ring

theorem edge_determinant (x b r : ℝ) :
    (α x*r*b)*(α x+h x*r*(b-1)) - (β x)^2*r*b =
      h x*b*r*(α x*(b-1)*r-x/2) := by
  unfold α β h
  ring

theorem interior_comparison (x k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hsmall : x ≤ 2/11) :
    x/2*((k+1)*(l+1)) ≤ h x*(k*l) := by
  have hprod : (k+1)*(l+1) ≤ 4*(k*l) := by
    nlinarith only [hk, hl, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)]
  have hscale : 2*x ≤ h x := by
    unfold h
    linarith
  calc
    x/2*((k+1)*(l+1)) ≤ x/2*(4*(k*l)) :=
      mul_le_mul_of_nonneg_left hprod (by linarith)
    _ = (2*x)*(k*l) := by ring
    _ ≤ h x*(k*l) := mul_le_mul_of_nonneg_right hscale (mul_nonneg (by linarith) (by linarith))

theorem edge_envelope (x b r : ℝ) (hb : 1 < b) :
    3*x*r-(b-1)*r^2 ≤ 9*x^2/(4*(b-1)) := by
  apply (le_div_iff₀ (show 0 < 4*(b-1) by linarith)).2
  nlinarith only [sq_nonneg (2*(b-1)*r-3*x)]

theorem edge_equality (x b : ℝ) (hb : 1 < b) :
    3*x*(3*x/(2*(b-1))) - (b-1)*(3*x/(2*(b-1)))^2 = 9*x^2/(4*(b-1)) := by
  field_simp [ne_of_gt (sub_pos.mpr hb)]
  ring

theorem half_transmission_frequencies :
    (6 : ℚ)*(1/2)*(3/2)^2/(2*3^4) = 1/24 ∧
    (12 : ℚ)*(1/2)^2*(3/2)^2/(2*3^5) = 1/72 ∧
    (12 : ℚ)*(1/2)*(3/2)^2/(2*3^5) = 1/36 ∧
    (1/24 : ℚ)+1/72+1/36 = 1/12 := by norm_num

theorem two_mode_constants :
    (3 : ℚ)*(2+2)/(2*2^5) = 3/16 ∧
    (3/16 : ℚ)/2*2^2 = 3/8 ∧
    (9 : ℚ)*2/(4*(2^2-1)) = 3/2 ∧
    (3/2 : ℚ)/(1/6) = 9 := by norm_num

theorem spectral_shift (u : ℝ) (hu : 0 ≤ u) :
    (4+3*u)/(6+3*u) - 2/3 = u/(6+3*u) := by
  field_simp [show 6+3*u ≠ 0 by linarith]
  ring

theorem binary_relative_entropy_coefficient :
    (1/6 : ℚ)^2/(2*(2/3)*(1-2/3)) = 1/16 := by norm_num

theorem collective_constants :
    (3985/1458 : ℚ)/16 = 3985/23328 ∧
    (6001/1458 + 6001/1458 : ℚ)/(3985/1458)-2 = 4032/3985 ∧
    (1 : ℚ) < 4032/3985 := by norm_num

def gainTable : List (ℚ × ℚ × ℕ) :=
  [(1, 1, 10000), (67/80, 54/67, 4534), (62/105, 45/62, 3087),
   (55/144, 15/22, 2455), (289/1232, 189/289, 2107),
   (2779/19968, 252/397, 1889), (29/360, 18/29, 1739),
   (249/5440, 405/664, 1631)]

theorem certificate_exponent : (60993429 : ℚ)/16777216 < 11/3 := by norm_num

theorem certificate_powers :
    gainTable.all (fun row =>
      decide ((row.2.2/10000 : ℚ)^3 ≤ row.2.1^11 ∧ 0 < row.2.1 ∧ row.2.1 ≤ 1)) = true := by
  norm_num [gainTable, List.all]

theorem certificate_gain :
    (7/4 : ℚ) < (gainTable.map (fun row => row.1*(row.2.2 : ℚ)/10000)).sum := by
  norm_num [gainTable, List.map, List.sum]

#print axioms determinant
#print axioms edge_determinant
#print axioms interior_comparison
#print axioms edge_envelope
#print axioms edge_equality
#print axioms half_transmission_frequencies
#print axioms two_mode_constants
#print axioms spectral_shift
#print axioms binary_relative_entropy_coefficient
#print axioms collective_constants
#print axioms certificate_exponent
#print axioms certificate_powers
#print axioms certificate_gain

end OpticalCapacity.MultiphotonDistillation
