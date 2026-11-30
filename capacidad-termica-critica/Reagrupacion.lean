import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
Cálculos algebraicos de la obstrucción para bloques que devuelven un par.
La identificación del efecto PPT y la realización LOCC se justifican en el texto.
-/
open scoped BigOperators
namespace Reagrupacion

theorem residuo_finito {ι : Type*} [Fintype ι]
    (p l h : ι → ℝ) (hsq : ∑ i, p i * (h i)^2 = 1) :
    let u := ∑ i, p i * (l i * h i)
    let g := max 0 u
    ∑ i, p i * (l i - h i * g)^2 = (∑ i, p i * (l i)^2) - g^2 := by
  have expand (g : ℝ) : ∑ i, p i * (l i - h i * g)^2 =
      (∑ i, p i * (l i)^2) - (2*g) * (∑ i, p i * (l i*h i)) +
      g^2 * (∑ i, p i * (h i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only
  rw [expand, hsq]
  by_cases ha : (∑ i, p i * (l i * h i)) ≤ 0
  · rw [max_eq_left ha]
    ring
  · rw [max_eq_right (le_of_not_ge ha)]
    ring

theorem error_de_clasificacion (a b : ℝ) (gap : 1 ≤ |a|-|b| ∨ 1 ≤ |b|-|a|) :
    1 ≤ (a-b)^2 := by
  have h1 : |a|-|b| ≤ |a-b| := by
    have h := abs_add_le (a-b) b
    rw [sub_add_cancel] at h
    linarith
  have h2 : |b|-|a| ≤ |a-b| := by
    have h := abs_add_le (b-a) a
    rw [sub_add_cancel, abs_sub_comm b a] at h
    linarith
  have hge : 1 ≤ |a-b| := gap.elim (fun h => h.trans h1) (fun h => h.trans h2)
  have hh := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hge
  simpa [abs_mul_abs_self, sq] using hh

theorem margen_natural (k : ℕ) : 2^(k+2) + 2 ≤ 3^(k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h2 : 2^(k+1+2) = 2^(k+2)*2 := by ring
    have h3 : 3^(k+1+2) = 3^(k+2)*3 := by ring
    rw [h2,h3]
    omega

theorem eficiencia (n eps err m : ℝ) (hn : 0 < n) (he : eps ≤ err)
    (hm : err ≤ n-m) : m/n ≤ 1-eps/n := by
  apply (div_le_iff₀ hn).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hn)]
  linarith

#print axioms residuo_finito
#print axioms error_de_clasificacion
#print axioms margen_natural
#print axioms eficiencia
end Reagrupacion
