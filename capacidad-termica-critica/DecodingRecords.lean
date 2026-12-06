import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

namespace OpticalCapacity.DecodingRecords

/-- The two crossed probabilities after the normal-form filter are equal. -/
theorem balanced_cross (e g l q : ℝ) (he : e ≠ 0) :
    (g*l/e) * (e*q) = g*l*q := by
  field_simp
  ring

/-- The Bell excess in the balanced optical state. -/
theorem edge_advantage (c l : ℝ) (hl : 0 ≤ l) :
    2*((1+c)/(2*(1+l)))-1 = (c-l)/(1+l) := by
  have hh : 1+l ≠ 0 := by linarith
  field_simp
  ring

/-- At the center the two neighboring weights can be charged to one edge. -/
theorem weight_exchange (l e : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2/5)
    (he : e ≤ 3/2) : l*(1+e) ≤ 1 := by
  nlinarith [mul_nonneg hl (sub_nonneg.mpr he)]

/-- In the other case the central vertex can accommodate both neighbors. -/
theorem capacity_exchange (l e : ℝ) (hl : 0 ≤ l) (hu : l ≤ 2/5)
    (he : 3/2 ≤ e) (hr : e*l ≤ 1) : 1/e+e*l^2 ≤ 1 := by
  have hpos : 0 < e := by linarith
  by_cases large : 2 ≤ e
  · have sq : (e*l)^2 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ 1+e*l)]
    have h : 1/e ≤ 1-e*l^2 := (div_le_iff₀ hpos).mpr (by nlinarith)
    linarith
  · have hsq : l^2 ≤ 4/25 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 2/5+l)]
    have hleft : 1/e ≤ 2/3 := (div_le_iff₀ hpos).mpr (by linarith)
    have hright : e*l^2 ≤ 2*(4/25) := by
      calc e*l^2 ≤ 2*l^2 := mul_le_mul_of_nonneg_right (le_of_not_ge large) (sq_nonneg l)
           _ ≤ _ := by linarith
    linarith

/-- Probability of excluding a new intersection in the random stabilizer count. -/
theorem transverse_step (v : ℝ) (h : 1 < v) :
    1-(v-1)/(v^2-1) = v/(v+1) := by
  have h1 : v+1 ≠ 0 := by linarith
  have h2 : v^2-1 ≠ 0 := by nlinarith [mul_pos (by linarith : 0 < v-1) (by linarith : 0 < v+1)]
  field_simp
  ring

/-- Averaging a Pauli character over the three possible axes. -/
theorem axis_bias (x : ℝ) : (1+x)/2+((1-x)/2)*(1/3-2/3)=(1+2*x)/3 := by ring

/-- Success-weighted advantage for a uniformly chosen one-of-four output frame. -/
theorem herald_score (f : ℝ) : (1/4:ℝ)*(2*f-1)=f/2-1/4 := by ring

#print axioms balanced_cross
#print axioms edge_advantage
#print axioms weight_exchange
#print axioms capacity_exchange
#print axioms transverse_step
#print axioms axis_bias
#print axioms herald_score

end OpticalCapacity.DecodingRecords
