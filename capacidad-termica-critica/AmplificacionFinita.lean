import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
Lemas finitos de la nota. Las constantes espectrales se certifican mediante
enteros en Python. La concentración uniforme y el instrumento se prueban en el texto.
-/
open scoped BigOperators

namespace AmplificacionFinita

/-- La transformación logarítmica compensa exactamente la aridad y los resultados
aleatorios de un nodo que se abre al reunir k registros. Funciona para ambos signos. -/
theorem exponencial_de_un_nodo {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (d k B : ℝ) (hd : d ≠ 0) (hk : k ≠ 0)
    (h : 0 < ∑ i, w i * Real.exp (d*z i)) :
    let r := ∑ i, w i * Real.exp (d*z i)
    let a := Real.log r / (d*k)
    ∑ i, w i * Real.exp (d*(B-k*a+z i)) = Real.exp (d*B) := by
  dsimp only
  set r := ∑ i, w i * Real.exp (d*z i) with hr
  have hp : 0 < r := h
  have aux (i : ι) : d*(B - k*(Real.log r/(d*k))+z i) =
      d*B - Real.log r + d*z i := by
    field_simp [hd, hk]
    ring
  calc
    ∑ i, w i * Real.exp (d*(B-k*(Real.log r/(d*k))+z i)) =
        (Real.exp (d*B)/r) * ∑ i, w i*Real.exp (d*z i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [aux i, Real.exp_add, Real.exp_sub, Real.exp_log hp]
      ring
    _ = Real.exp (d*B) := by
      rw [← hr]
      exact div_mul_cancel₀ _ (ne_of_gt hp)

theorem margen_finito (s : ℝ) (hs : 1 < s) :
    ((s-2)/(s-1))*(s-1)=s-2 :=
  div_mul_cancel₀ _ (by linarith)

theorem coste_de_mezclar (p good f g : ℝ) (hg : g < 1)
    (hf : p*f ≤ (p-good)*g+good) :
    p*(f-g)/(1-g) ≤ good := by
  apply (div_le_iff₀ (show (0:ℝ)<1-g by linarith)).2
  nlinarith

/-- Segundo momento de un hash de una subdistribución después de centrar cada caja. -/
theorem cajas_centradas {ι : Type*} [Fintype ι] (q : ι → ℝ) (u : ℝ) :
    ∑ i, (q i-u)^2 =
    (∑ i, (q i)^2) - (2*u)*(∑ i, q i) + (∑ _i : ι, u^2) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- El valor inicial queda dominado por el coste de muchos cruces en la escala elegida. -/
theorem corte_positivo (n x y k d m : ℝ) (hy : 0 < y)
    (h1 : n*x ≤ d/(k*y)) (h2 : d/k ≤ m/2) :
    n*x ≤ m/(2*y) := by
  apply h1.trans
  have h3 : d/(k*y) = (d/k)/y := by rw [div_div]
  rw [h3]
  have h4 := div_le_div_of_nonneg_right h2 hy.le
  simpa only [div_div] using h4

#print axioms exponencial_de_un_nodo
#print axioms margen_finito
#print axioms coste_de_mezclar
#print axioms cajas_centradas
#print axioms corte_positivo
end AmplificacionFinita

