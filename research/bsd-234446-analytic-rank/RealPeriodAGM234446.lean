-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The real AGM period attached to 234446.a1

Completing the square in the minimal model gives
(2y+x)² = 4x³ - 3x² - 316x + 1156. We isolate all three real roots and
bound the standard AGM expression for the least positive real period.
The real period convention here is the period of the identity component.
-/

noncomputable section

namespace LeftToSolve.BSD.Period234446

def cubic (x : ℝ) : ℝ := 4*x^3 - 3*x^2 - 316*x + 1156

/-- Roots in disjoint rational isolating intervals, in ascending order. -/
structure Roots where
  lower : ℝ
  middle : ℝ
  upper : ℝ
  low_zero : cubic lower = 0
  mid_zero : cubic middle = 0
  high_zero : cubic upper = 0
  low_bounds : lower ∈ Set.Icc (-41/4:ℝ) (-10)
  mid_bounds : middle ∈ Set.Icc (5:ℝ) (21/4)
  high_bounds : upper ∈ Set.Icc (22/4:ℝ) (23/4)

private theorem continuous_cubic : Continuous cubic := by
  unfold cubic
  fun_prop

theorem roots_exist : Nonempty Roots := by
  obtain ⟨l,hl,el⟩ := intermediate_value_Icc (a := (-41/4:ℝ)) (b := -10) (by norm_num)
    continuous_cubic.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic (-41/4)) (cubic (-10)) by norm_num [cubic])
  obtain ⟨m,hm,em⟩ := intermediate_value_Icc' (a := (5:ℝ)) (b := 21/4) (by norm_num)
    continuous_cubic.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic (21/4)) (cubic 5) by norm_num [cubic])
  obtain ⟨u,hu,eu⟩ := intermediate_value_Icc (a := (22/4:ℝ)) (b := 23/4) (by norm_num)
    continuous_cubic.continuousOn (show (0:ℝ) ∈ Set.Icc (cubic (22/4)) (cubic (23/4)) by norm_num [cubic])
  exact ⟨⟨l,m,u,el,em,eu,hl,hm,hu⟩⟩

private theorem factor_at (a x : ℝ) :
    cubic x - cubic a = (x-a)*(4*(x^2+x*a+a^2)-3*(x+a)-316) := by
  unfold cubic
  ring

theorem Roots.factor (r : Roots) (x : ℝ) :
    cubic x = 4*(x-r.lower)*(x-r.middle)*(x-r.upper) := by
  obtain ⟨l,m,u,hl,hm,hu,⟨_,hlmax⟩,⟨hmmin,hmmax⟩,⟨humin,_⟩⟩ := r
  change cubic x = 4*(x-l)*(x-m)*(x-u)
  let q := fun s : ℝ => 4*(s^2+s*l+l^2)-3*(s+l)-316
  have eq_at (s : ℝ) : cubic s = (s-l)*q s := by simpa [hl,q] using factor_at l s
  have qm : q m = 0 := (mul_eq_zero.mp ((eq_at m).symm.trans hm)).resolve_left (by linarith)
  have qu : q u = 0 := (mul_eq_zero.mp ((eq_at u).symm.trans hu)).resolve_left (by linarith)
  have dq (s : ℝ) : q s - q m = (s-m)*(4*(s+m+l)-3) := by dsimp [q]; ring
  have sum : 4*(u+m+l)-3 = 0 := by
    have h := (dq u).symm
    rw [qu,qm,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have f := dq x
  rw [qm,sub_zero,show 4*(x+m+l)-3 = 4*(x-u) by linarith only [sum]] at f
  rw [eq_at x,f]
  ring

theorem roots_unique (r s : Roots) : r = s := by
  have classifies (x : ℝ) (hx : cubic x = 0) : x = r.lower ∨ x = r.middle ∨ x = r.upper := by
    rw [r.factor] at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))
      · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h))
  have sl := s.low_bounds; have sm := s.mid_bounds; have su := s.high_bounds
  have rl := r.low_bounds; have rm := r.mid_bounds; have ru := r.high_bounds
  have hl : s.lower = r.lower := by
    rcases classifies _ s.low_zero with h|h|h
    · exact h
    · linarith [sl.2,rm.1]
    · linarith [sl.2,ru.1]
  have hm : s.middle = r.middle := by
    rcases classifies _ s.mid_zero with h|h|h
    · linarith [sm.1,rl.2]
    · exact h
    · linarith [sm.2,ru.1]
  have hu : s.upper = r.upper := by
    rcases classifies _ s.high_zero with h|h|h
    · linarith [su.1,rl.2]
    · linarith [su.1,rm.2]
    · exact h
  cases s; cases r; cases hl; cases hm; cases hu; rfl

/-- Gauss's period formula for a real elliptic curve with three real roots.
The factor of 4 in the completed-square equation is absorbed by the formula. -/
def agmPeriod (r : Roots) : ℝ := Real.pi /
  (NNReal.agm (NNReal.sqrt (r.upper-r.lower).toNNReal)
    (NNReal.sqrt (r.upper-r.middle).toNNReal) : ℝ)

theorem agmPeriod_gt_one (r : Roots) : 1 < agmPeriod r := by
  obtain ⟨ll,lu⟩ := r.low_bounds
  obtain ⟨ml,mu⟩ := r.mid_bounds
  obtain ⟨ul,uu⟩ := r.high_bounds
  have ds : 0 < r.upper-r.lower := by linarith
  have dm : 0 < r.upper-r.middle := by linarith
  let a := NNReal.sqrt (r.upper-r.lower).toNNReal
  let b := NNReal.sqrt (r.upper-r.middle).toNNReal
  have pa : 0 < a := NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr ds)
  have pb : 0 < b := NNReal.sqrt_pos.mpr (Real.toNNReal_pos.mpr dm)
  have hpos : 0 < (NNReal.agm a b : ℝ) := by exact_mod_cast NNReal.agm_pos pa pb
  have ha : (a : ℝ) ≤ 4 := by
    dsimp only [a]; rw [Real.coe_sqrt, Real.coe_toNNReal _ ds.le, Real.sqrt_le_left (by norm_num)]; linarith
  have hb : (b : ℝ) ≤ 1 := by
    dsimp only [b]; rw [Real.coe_sqrt, Real.coe_toNNReal _ dm.le, Real.sqrt_le_left (by norm_num)]; linarith
  have hmean : NNReal.agm a b ≤ (a+b)/2 := by simpa using (NNReal.agm_le_agmSequences_snd (x:=a) (y:=b) 0)
  have hreal : (NNReal.agm a b : ℝ) ≤ ((a:ℝ)+b)/2 := by exact_mod_cast hmean
  change 1 < Real.pi / (NNReal.agm a b : ℝ)
  apply (lt_div_iff₀ hpos).2
  linarith only [Real.pi_gt_three,ha,hb,hreal]

/-- The uniquely isolated roots determine a single positive period expression. -/
def realAGMPeriod : ℝ := agmPeriod (Classical.choice roots_exist)

theorem one_lt_realAGMPeriod : 1 < realAGMPeriod := agmPeriod_gt_one _

end LeftToSolve.BSD.Period234446

#print axioms LeftToSolve.BSD.Period234446.roots_exist
#print axioms LeftToSolve.BSD.Period234446.Roots.factor
#print axioms LeftToSolve.BSD.Period234446.agmPeriod_gt_one

#print axioms LeftToSolve.BSD.Period234446.roots_unique
#print axioms LeftToSolve.BSD.Period234446.one_lt_realAGMPeriod
