import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar identities used in the parity-network manuscript.
The erasure comparison, quantum protocols and limiting arguments are in the text. -/

namespace OpticalCapacity.CycleChecks

noncomputable def s (x : ℝ) := (2+x)/3
noncomputable def p (x : ℝ) := (1-x)/3
noncomputable def c (x : ℝ) := (1+2*x)/3

theorem probabilities (x : ℝ) : s x + p x = 1 ∧ c x - p x = x := by
  constructor
  · unfold s p
    ring
  · unfold c p
    ring

theorem erasure_endpoint : c 0 ^ 2 / s 0 = 1/6 := by norm_num [c,s]

theorem trivalent_denominator (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    1/18 ≤ s x/4 - p x ^ 2 := by
  unfold s p
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem trivalent_feasible (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/10) :
    c x ^ 2 ≤ s x/4 := by
  unfold c s
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem variance_ratio (c p l : ℝ) (hl : l ≠ 0) (hd : l^2-p^2 ≠ 0) :
    ((c-p)/l)^2 / (1-(p/l)^2) = (c-p)^2 / (l^2-p^2) := by
  have h1 : 1 - (p/l)^2 ≠ 0 := by
    intro h
    apply hd
    field_simp at h
    nlinarith
  field_simp

theorem binary_contraction_curvature (t u : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1-u^2 ≤ 1-(t*u)^2 := by
  nlinarith [mul_nonneg (sq_nonneg u) (mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 1+t by linarith))]

theorem triple_gain_identity (x : ℝ) :
    c x ^ 3 - p x ^ 3 = x*(s x ^ 3 + p x ^ 3) := by
  unfold c p s
  ring

theorem triple_success (x : ℝ) : s x ^ 3 + p x ^ 3 = (1+x+x^2)/3 := by
  unfold s p
  ring

theorem two_site_improvement_numerator (x : ℝ) :
    9*(c x ^ 2 - p x ^ 2 - x*(s x ^ 2 + p x ^ 2)) =
      x*(1-x)*(1+2*x) := by
  unfold c p s
  ring

theorem consecutive_repetitions (u v h r : ℝ) :
    (u*h-v*r)*(1+v)-(u-v)*(1+v*r) =
      -u*(1-h) + v*(1-r) + u*v*(h-r) := by ring

theorem critical_survival (z b d : ℝ) (hz : 0 < z) (hb : 0 < b)
    (hrec : z ≤ d*b*z - (b*z)^2) : z ≤ (d*b-1)/b^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hb)).2
  by_contra! h
  have h' := mul_pos (sub_pos.mpr h) hz
  nlinarith

theorem cycle_ratio (z : ℝ) (hz : z ≠ -1) :
    (1 - z^2)/(1+z) = 1-z := by
  have den : 1+z ≠ 0 := by intro h; apply hz; linarith
  field_simp
  ring

#print axioms probabilities
#print axioms erasure_endpoint
#print axioms trivalent_denominator
#print axioms trivalent_feasible
#print axioms variance_ratio
#print axioms binary_contraction_curvature
#print axioms triple_gain_identity
#print axioms triple_success
#print axioms two_site_improvement_numerator
#print axioms consecutive_repetitions
#print axioms critical_survival
#print axioms cycle_ratio

theorem rank_coefficient (s p : ℝ) (hs : 0 < s) (hp : 0 < p) (h : p < s) :
    (p/s) / ((1-p/s)*(s^2*(p/s)-p^2)) = 1/(s-p)^2 := by
  have hsp : s-p ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have hprod : s*p-p^2 ≠ 0 := by
    rw [show s*p-p^2 = p*(s-p) by ring]
    exact mul_ne_zero (ne_of_gt hp) hsp
  have hspp : s^2*(p/s)-p^2 = s*p-p^2 := by
    field_simp
    ring
  rw [hspp]
  field_simp
  ring

theorem perron_vector (z : ℝ) (hz : z^2 = 5) :
    9*(2+z)+z+4 = (6+2*z)*(2+z) ∧
    3*(2+z)+3*z+4 = (6+2*z)*z ∧
    (2+z)+z+4 = 6+2*z := by
  constructor
  · nlinarith
  constructor
  · nlinarith
  · ring

theorem matching_slope (z : ℝ) (hz : z^2 = 5) (hle : z < 7) :
    6*(1+z)/(14-2*z) = (9+6*z)/11 := by
  have hd : 14-2*z ≠ 0 := by linarith
  field_simp
  nlinarith

#print axioms rank_coefficient
#print axioms perron_vector
#print axioms matching_slope

end OpticalCapacity.CycleChecks
