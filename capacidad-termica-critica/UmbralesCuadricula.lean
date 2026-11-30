import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Complex.Basic

open Polynomial

namespace UmbralesCuadricula

noncomputable section

/-- Forward difference, after subtracting the slope of conjugation on a row. -/
def rowDifference (p : Polynomial ℂ) : Polynomial ℂ :=
  p.comp (X + C 1) - p - C 1

theorem rowDifference_eval (p : Polynomial ℂ) (z : ℂ) :
    (rowDifference p).eval z = p.eval (z + 1) - p.eval z - 1 := by
  simp [rowDifference, eval_comp]

private theorem rowDifference_degree_lt (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    (rowDifference p).degree < p.degree := by
  have p0 : p ≠ 0 := by
    intro he
    simp [he] at hp
  have hnd : (p.comp (X + C 1)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have c0 : p.comp (X + C 1) ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hnd
    omega
  have hd : (p.comp (X + C 1)).degree = p.degree := by
    rw [degree_eq_natDegree c0, degree_eq_natDegree p0, hnd]
  have hlc : (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
    have hd1 : (X + C (1 : ℂ)).natDegree ≠ 0 := by rw [natDegree_X_add_C]; decide
    rw [leadingCoeff_comp hd1, leadingCoeff_X_add_C, one_pow, mul_one]
  have hdiff : (p.comp (X + C 1) - p).degree < p.degree := by
    rw [← hd]
    exact degree_sub_lt hd c0 hlc
  have hc : (C (1 : ℂ)).degree < p.degree := by
    calc
      (C (1 : ℂ)).degree ≤ 0 := degree_C_le
      _ < p.degree := by
        rw [degree_eq_natDegree p0]
        exact_mod_cast hp
  exact (degree_sub_le _ _).trans_lt (max_lt hdiff hc)

private def point (a b : ℕ) : ℂ :=
  (a : ℂ) + (b : ℂ) * Complex.I

private theorem point_injective : Function.Injective (fun ab : ℕ × ℕ => point ab.1 ab.2) := by
  intro a b hab
  apply Prod.ext
  · have hr := congrArg Complex.re hab
    simp [point, Complex.mul_re] at hr
    exact_mod_cast hr
  · have hi := congrArg Complex.im hab
    simp [point, Complex.mul_im] at hi
    exact_mod_cast hi

/-- An interpolant of complex conjugation on an M by M square has at least
M(M-1)+1 degrees. The theorem applies to the translated square as used in
the interpolation proof. -/
theorem conjugate_grid_degree (M : ℕ) (hM : 2 ≤ M) (p : Polynomial ℂ)
    (h : ∀ a b : ℕ, a < M → b < M →
      p.eval (point a b) = (a : ℂ) - (b : ℂ) * Complex.I) :
    M * (M - 1) + 1 ≤ p.natDegree := by
  classical
  have h0 : p.eval 0 = 0 := by simpa [point] using h 0 0 (by omega) (by omega)
  have h1 : p.eval 1 = 1 := by simpa [point] using h 1 0 (by omega) (by omega)
  have hp : 0 < p.natDegree := by
    by_contra! hn
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
    have hc : p.eval 0 = p.eval 1 := calc
      p.eval 0 = (C (p.coeff 0)).eval 0 := congrArg (eval 0) he
      _ = (C (p.coeff 0)).eval 1 := by simp
      _ = p.eval 1 := congrArg (eval 1) he.symm
    rw [h0, h1] at hc
    exact zero_ne_one hc
  have hnz : rowDifference p ≠ 0 := by
    intro he
    have step (z : ℂ) : p.eval (z + 1) = p.eval z + 1 := by
      have ee := rowDifference_eval p z
      rw [he, eval_zero] at ee
      have diff : p.eval (z + 1) - p.eval z = (1 : ℂ) := sub_eq_zero.mp ee.symm
      calc
        p.eval (z + 1) = (p.eval (z + 1) - p.eval z) + p.eval z := by ring
        _ = p.eval z + 1 := by rw [diff, add_comm]
    have all (n : ℕ) : p.eval (n : ℂ) = (n : ℂ) := by
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [Nat.cast_succ, step, ih]
    have same : p = X := by
      apply eq_of_infinite_eval_eq
      have hinj : Function.Injective (fun n : ℕ => (n : ℂ)) := by
        intro a b e
        change (a : ℂ) = (b : ℂ) at e
        exact_mod_cast e
      apply Set.Infinite.mono _ (Set.infinite_range_of_injective hinj)
      rintro z ⟨n, rfl⟩
      simpa using all n
    have hi := h 0 1 (by omega) (by omega)
    simp [same, point] at hi
    have hr := congrArg Complex.im hi
    norm_num at hr
  let pts := ((Finset.range (M - 1)).product (Finset.range M)).image
      (fun ab : ℕ × ℕ => point ab.1 ab.2)
  have hcard : pts.card = M * (M - 1) := by
    simp [pts, Finset.card_image_of_injective _ point_injective, Nat.mul_comm]
  have hroots : pts ⊆ (rowDifference p).roots.toFinset := by
    intro z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    have ha : a < M - 1 := Finset.mem_range.mp (Finset.mem_product.mp hab).1
    have hb : b < M := Finset.mem_range.mp (Finset.mem_product.mp hab).2
    have translate : point a b + 1 = point (a + 1) b := by
      simp only [point, Nat.cast_add, Nat.cast_one]
      ring
    rw [Multiset.mem_toFinset, mem_roots hnz, IsRoot, rowDifference_eval, translate]
    rw [h (a+1) b (by omega) hb, h a b (by omega) hb, Nat.cast_add, Nat.cast_one]
    ring
  have hc := (Finset.card_le_card hroots).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' (rowDifference p)))
  rw [hcard] at hc
  have hdeg := rowDifference_degree_lt p hp
  have p0 : p ≠ 0 := by
    intro e
    simp [e] at hp
  rw [degree_eq_natDegree hnz, degree_eq_natDegree p0] at hdeg
  have hnat : (rowDifference p).natDegree < p.natDegree := WithBot.coe_lt_coe.mp hdeg
  omega

/-- Translations of the grid and of the interpolation data preserve the bound. -/
theorem translated_grid_degree (M : ℕ) (hM : 2 ≤ M) (p : Polynomial ℂ)
    (origin constant : ℂ)
    (h : ∀ a b : ℕ, a < M → b < M →
      p.eval (origin + point a b) = constant + (a : ℂ) - (b : ℂ) * Complex.I) :
    M * (M - 1) + 1 ≤ p.natDegree := by
  let shifted := p.comp (X + C origin) - C constant
  have hshifted (a b : ℕ) (ha : a < M) (hb : b < M) :
      shifted.eval (point a b) = (a : ℂ) - (b : ℂ) * Complex.I := by
    simp only [shifted, eval_sub, eval_comp, eval_add, eval_X, eval_C]
    rw [add_comm (point a b) origin, h a b ha hb]
    ring
  have hdeg : shifted.natDegree ≤ p.natDegree := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_C, max_eq_left (Nat.zero_le _)]
  exact (conjugate_grid_degree M hM shifted hshifted).trans hdeg

#print axioms translated_grid_degree

end

end UmbralesCuadricula
