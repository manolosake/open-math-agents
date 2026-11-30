import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Polynomial
namespace InstrumentoYConteo

theorem marcas (p z : ℚ) (h : 1 - p ≠ 0) :
    (1-p) * (1 - (1-2*p)/(1-p) + ((1-2*p)/(1-p))*z) - p = (1-2*p)*z := by
  field_simp [h]
  ring

theorem efecto_activo (d h : ℚ) (ha : d^2 - 1 ≠ 0) (hb : d-2 ≠ 0) :
    ((d^2-1)/(d-2)) * (h + (1-h)*(2*d-1)/(d^2-1)) =
    (2*d-1)/(d-2) + d*h := by
  field_simp [ha,hb]
  ring

/-- La banda de Bell impone el primer divisor y la banda de singletes el segundo. -/
theorem rigidez (g : Polynomial ℚ) (l r : ℕ)
    (hg : g.natDegree ≤ l+r) (h₀ : X^l ∣ g) (h₁ : (X+C (1:ℚ))^r ∣ g) :
    ∃ a : ℚ, g = (X^l * (X+C (1:ℚ))^r) * C a := by
  have cop : IsCoprime (X : Polynomial ℚ) (X+C (1:ℚ)) := by
    refine ⟨-1, 1, ?_⟩
    simp
  have cp : IsCoprime ((X : Polynomial ℚ)^l) ((X+C (1:ℚ))^r) := cop.pow
  obtain ⟨q, hq⟩ := cp.mul_dvd h₀ h₁
  by_cases hzero : q = 0
  · exact ⟨0, by simpa [hzero] using hq⟩
  have hu : (X+C (1:ℚ)) ≠ 0 := X_add_C_ne_zero 1
  have hh : (X : Polynomial ℚ)^l * (X+C (1:ℚ))^r ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hu)
  have hd : ((X : Polynomial ℚ)^l * (X+C (1:ℚ))^r).natDegree = l+r := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hu),
      natDegree_X_pow, Polynomial.natDegree_pow, natDegree_X_add_C, Nat.mul_one]
  rw [hq, natDegree_mul hh hzero, hd] at hg
  have hq0 : q.natDegree = 0 := by omega
  exact ⟨q.coeff 0, hq.trans (congrArg _ (eq_C_of_natDegree_eq_zero hq0))⟩

end InstrumentoYConteo
