import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar certificates for pooling and the two quotient spectra.
The decoder optimum is checked by exact enumeration in the accompanying
Python program. The quantum and asymptotic arguments are in the manuscript. -/

namespace OpticalCapacity.SyndromeRegisters

theorem matched_yield :
    ((14 / 27 : ℚ) * (3 / 14)) / 6 = 1 / 54 := by norm_num

theorem opposite_first_yield :
    ((13 / 27 : ℚ) * (41 / 182) + (14 / 27 - 13 / 27) * (3 / 14) / 2) / 3 =
      85 / 2268 := by norm_num

theorem pooling_ratio :
    (85 / 2268 : ℚ) / (1 / 54) = 85 / 42 := by norm_num

theorem returned_yield :
    (13 / 81 : ℚ) * (16 / 91) + (1 / 162) * (30 / 49) = 127 / 3969 := by norm_num

theorem recycled_yield :
    (85 / 2268 : ℚ) / (1 - 127 / 3969) = 35 / 904 := by norm_num

theorem four_site_comparison :
    (35 / 904 : ℚ) / (1 / 27) = 945 / 904 := by norm_num

theorem pooling_exchange (a b c t : ℚ) :
    t * b - (t * a + t * c) / 2 = t * (2 * b - a - c) / 2 := by ring

theorem global_score :
    (61 / 243 : ℚ) * (1728 / 1769) + 3 * (182 / 729) * (1776 / 1183) =
      41824 / 30537 := by norm_num

theorem mismatch_share :
    (3 * (182 / 729 : ℚ) * (1776 / 1183)) / (41824 / 30537) =
      1073 / 1307 := by norm_num

theorem absolute_spectral_mass (x : ℚ) :
    3 * ((2 + x) / 6) + x / 2 = 1 + x := by ring

theorem spectral_purity (x : ℚ) :
    3 * ((2 + x) / 6)^2 + (-x / 2)^2 = (1 + x + x^2) / 3 := by ring

theorem likelihood_second_moment (x : ℚ) :
    ((1 + x)^2 + (1 - x)^2) / 2 = 1 + x^2 := by ring

#print axioms matched_yield
#print axioms opposite_first_yield
#print axioms pooling_ratio
#print axioms returned_yield
#print axioms recycled_yield
#print axioms four_site_comparison
#print axioms pooling_exchange
#print axioms global_score
#print axioms mismatch_share
#print axioms absolute_spectral_mass
#print axioms spectral_purity
#print axioms likelihood_second_moment

end OpticalCapacity.SyndromeRegisters
