import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar checks for pooled-error budgets and physical measurement thresholds.
The code-switching and Gaussian theorems are analytic results in the manuscript. -/

namespace OpticalCapacity.PooledProfiles

theorem pool_example_first : ((10 / 100 : ℚ) + 20 / 100) / 2 = 15 / 100 := by norm_num
theorem pool_example_second : ((44 / 100 : ℚ) + 23 / 100) / 2 = 335 / 1000 := by norm_num
theorem isolated_prefix_ratio : (485 / 1000 : ℚ) / (54 / 100) = 97 / 108 := by norm_num
theorem isolated_first_ratio : (15 / 100 : ℚ) / (20 / 100) = 3 / 4 := by norm_num

theorem count_from_mixture (h w a b : ℚ) :
    (a+b)*(h*w) = a*h*w+b*h*w := by ring

theorem two_stage_crossing (a H h : ℚ) :
    (1-a)*(2-H) + a*(1-h) - a*(H-h) = 2-H-a := by ring

theorem mixed_score_variance (a : ℚ) :
    (1-a)*1 + a*((2/3)*(1/2)^2+(1/3)*(-1)^2) = 1-a/2 := by ring

theorem pilot_likelihood_moment (x : ℚ) :
    (2/3)*(1+x/2)^2+(1/3)*(1-x)^2 = 1+x^2/2 := by ring

theorem phase_entropy_difference (h p : ℚ) :
    (2-h) - (1-p) = 1-(h-p) := by ring

theorem routing_count (m j : ℚ) :
    (m-j+1)*(m-(m-j+1))-2*j*(m-j+1) = -(m-j+1)*(j+1) := by ring

theorem recycling_value :
    (85/2268 : ℚ)+(35/904)*(127/3969)=35/904 := by norm_num

theorem two_point_information_loss (p q a b : ℚ) :
    (p+q)*(p*a^2+q*b^2) - (p*a+q*b)^2 = p*q*(a-b)^2 := by ring

theorem four_site_loss_fraction :
    (25441/77490 : ℚ) - 3*(1322/38745) = 17509/77490 := by norm_num

#print axioms pool_example_first
#print axioms pool_example_second
#print axioms isolated_prefix_ratio
#print axioms isolated_first_ratio
#print axioms count_from_mixture
#print axioms two_stage_crossing
#print axioms mixed_score_variance
#print axioms pilot_likelihood_moment
#print axioms phase_entropy_difference
#print axioms routing_count
#print axioms recycling_value
#print axioms two_point_information_loss
#print axioms four_site_loss_fraction

end OpticalCapacity.PooledProfiles
