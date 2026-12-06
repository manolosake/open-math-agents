import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Scalar certificates for the rate and purification manuscript.
The LOCC classification and local-filter compactness argument are analytical. -/

namespace OpticalCapacity.CollectiveSyndromeDistillation

theorem matched_numerator (x y u v w : ℝ) :
    (1+x)*(1+y)-1 +
      ((1-x)*(1+y)-(1+2*x))*u/3 +
      ((1+x)*(1-y)-(1+2*y))*v/3 +
      ((1-x)*(1-y)-(1+2*x)*(1+2*y))*w/9 =
    (x+y+x*y)*(1-(u+v+w)/3) + 2*(x-y)*(v-u)/3 := by
  ring

theorem matched_denominator (a b u v w : ℝ) :
    1 + a*u+b*v+a*b*w =
    1+a*b*(u+v+w)+a*(1-b)*u+b*(1-a)*v := by ring

theorem parity_balance (x y : ℝ) :
    (2/3:ℝ)*(x+y+x*y)*(5+x+y+2*x*y) =
      3*(x+y+x*y)*(1+((1+2*x)/3)*((1+2*y)/3)) := by ring

theorem spectator_balance (x y : ℝ) :
    (2/3:ℝ)*(x+y+x*y)+2*(x-y)/3 = x*(1+(1+2*y)/3) := by ring

theorem optimal_tangent_switch (r : ℝ) :
    1 < 3*(1+r)/5 ↔ 2/3 < r := by constructor <;> intro h <;> linarith

theorem critical_yield_of_parity :
    (5/9:ℝ)/2*(6/5)^2=2/5 := by norm_num

theorem word_root_identity (z k q : ℝ) (h : z^2-k*q*z-(1-q)=0) :
    (z-1)*(z+1-q)=(k-1)*q*z := by nlinarith

theorem odds_difference (b g : ℝ) :
    (1+b)*(1-b*g)-(1-b)*(1+b*g)=2*b*(1-g) := by ring

theorem odds_sum (b g : ℝ) :
    (1+b)*(1-b*g)+(1-b)*(1+b*g)=2*(1-b^2*g) := by ring

#print axioms matched_numerator
#print axioms matched_denominator
#print axioms parity_balance
#print axioms spectator_balance
#print axioms optimal_tangent_switch
#print axioms critical_yield_of_parity
#print axioms word_root_identity
#print axioms odds_difference
#print axioms odds_sum

end OpticalCapacity.CollectiveSyndromeDistillation
