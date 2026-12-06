import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar steps in the optical encoder proof. The product-Kraus reduction,
convex decompositions, asymptotic optimization and resource theorems are
proved in the accompanying research note. -/

namespace OpticalCapacity.IsotropicOpticalEncoder

theorem ratio_monotone (a d p q : ℝ) (ha : 0 ≤ a) (hpq : p ≤ q)
    (hu : 0 < a + d*p) (hv : 0 < a + d*q) :
    p / (a+d*p) ≤ q / (a+d*q) := by
  apply (div_le_div_iff₀ hu hv).2
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hpq)]

theorem midpoint_concavity_numerator (a d p q : ℝ) :
    (p+q)*(a+d*p)*(a+d*q) -
      (p*(a+d*q)+q*(a+d*p))*(a+d*(p+q)/2) = a*d*(p-q)^2/2 := by
  ring

theorem excess_determinant_numerator (t m b u : ℝ) :
    m^2*(1-t)*t - t*(1+(b-1-m)*t+(b*m-1)*t*u) =
      t*(m^2-1-t*(m^2+b-1-m+(b*m-1)*u)) := by
  ring

theorem weak_coefficient (eps b u : ℝ) :
    (1+eps)^2+b-1-(1+eps)+(b*(1+eps)-1)*u =
      (b-1)*(1+u)+eps*(1+b*u)+eps^2 := by
  ring

theorem maximum_parabola_identity (a t d : ℝ) :
    a^2 - 4*d*(t*(a-d*t)) = (a-2*d*t)^2 := by
  ring

theorem limiting_root_identity (r c : ℝ) (hc : c ≠ 0) (hc1 : 1+c ≠ 0) :
    (r*c/(1+c))^2 - (r-1-1/c)*(c/(1+c))*(r*c/(1+c)) - r*c/(1+c) = 0 := by
  field_simp
  ring

theorem separable_mixture_weight (d m : ℝ) (hd : d+m ≠ 0) :
    1-(m-1)/(d+m) = (d+1)/(d+m) := by
  field_simp
  ring

theorem matching_weights (groups k m d : ℝ) (hd : d ≠ 0) (hdm : d+m ≠ 0) :
    groups * (k*(k+m)/(d*(d+m))) = (groups*k/d)*((k+m)/(d+m)) := by
  field_simp
  ring

#print axioms ratio_monotone
#print axioms midpoint_concavity_numerator
#print axioms excess_determinant_numerator
#print axioms weak_coefficient
#print axioms maximum_parabola_identity
#print axioms limiting_root_identity
#print axioms separable_mixture_weight
#print axioms matching_weights

end OpticalCapacity.IsotropicOpticalEncoder
