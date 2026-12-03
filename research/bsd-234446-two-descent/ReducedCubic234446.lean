-- SPDX-License-Identifier: Apache-2.0
import DescentValuations234446
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Topology.Order.IntermediateValue

/-!
# A reduced cubic generator for 234446.a1

The descent field also has an integral generator satisfying
`a³ - a² - 64a + 170 = 0`. The change of generators is explicit in both
directions. Its denominator is a power of two, as needed for the
prime-ideal calculation in the descent.
-/

namespace LeftToSolve.BSD.Curve234446

open Matrix Module Polynomial
open scoped NumberField

private noncomputable abbrev theta : CubicField := AdjoinRoot.root (shortCubic (-1267 : ℚ) 17230)

private noncomputable def reducedPolynomial : ℚ[X] :=
  X ^ 3 + (C (-1) * X ^ 2 + C (-64) * X + C 170)

/-- The monic cubic for the generator of the ring of integers. -/
noncomputable def reducedIntegralCubic : ℤ[X] :=
  X ^ 3 + (C (-1) * X ^ 2 + C (-64) * X + C 170)

private theorem reducedPolynomial_monic : reducedPolynomial.Monic := by
  unfold reducedPolynomial
  exact monic_X_pow_add degree_quadratic_lt

private theorem reducedPolynomial_natDegree : reducedPolynomial.natDegree = 3 := by
  unfold reducedPolynomial
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_quadratic_le.trans_lt (by decide)

/-- The reduced generator as an element of the original descent field. -/
noncomputable def reducedGenerator : CubicField :=
  algebraMap ℚ CubicField (1 / 16) * (850 - 23 * theta - theta ^ 2)

private theorem reduction_scalar : algebraMap ℚ CubicField (1 / 16) =
    (1 / 16 : CubicField) := by rw [map_div₀, map_one, map_ofNat]

theorem reducedGenerator_equation :
    reducedGenerator ^ 3 - reducedGenerator ^ 2 - 64 * reducedGenerator + 170 = 0 := by
  unfold reducedGenerator
  rw [reduction_scalar]
  linear_combination
    ((34204 - 320 * theta - 69 * theta ^ 2 - theta ^ 3) / 4096) * descentRoot_equation

theorem theta_eq_reducedGenerator :
    theta = 45 - 6 * reducedGenerator - reducedGenerator ^ 2 := by
  unfold reducedGenerator
  rw [reduction_scalar]
  linear_combination ((46 + theta) / 256) * descentRoot_equation

theorem reducedGenerator_isIntegral : IsIntegral ℤ reducedGenerator := by
  let g : ℤ[X] := X ^ 3 - X ^ 2 - C 64 * X + C 170
  refine ⟨g, ?_, ?_⟩
  · unfold g
    monicity!
  · simpa [g, aeval_def, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow,
      eval₂_X, eval₂_C] using reducedGenerator_equation

private abbrev ReducedAlgebra := AdjoinRoot reducedPolynomial

private noncomputable abbrev alpha : ReducedAlgebra := AdjoinRoot.root reducedPolynomial

private theorem alpha_equation : alpha ^ 3 - alpha ^ 2 - 64 * alpha + 170 = 0 := by
  have h := AdjoinRoot.mk_self (f := reducedPolynomial)
  change AdjoinRoot.mk reducedPolynomial
    (X ^ 3 + (C (-1) * X ^ 2 + C (-64) * X + C 170)) = 0 at h
  simp only [map_add, map_pow, map_mul, map_neg, map_one, map_ofNat,
    AdjoinRoot.mk_X] at h
  linear_combination h

private noncomputable def thetaInReduced : ReducedAlgebra := 45 - 6 * alpha - alpha ^ 2

private theorem thetaInReduced_equation :
    thetaInReduced ^ 3 - 1267 * thetaInReduced + 17230 = 0 := by
  unfold thetaInReduced
  linear_combination (302 - 56 * alpha - 19 * alpha ^ 2 - alpha ^ 3) * alpha_equation

private theorem alpha_eq_thetaInReduced :
    alpha = algebraMap ℚ ReducedAlgebra (1 / 16) *
      (850 - 23 * thetaInReduced - thetaInReduced ^ 2) := by
  have hScale : (16 : ReducedAlgebra) * algebraMap ℚ ReducedAlgebra (1 / 16) = 1 := by
    rw [← map_ofNat (algebraMap ℚ ReducedAlgebra), ← map_mul]
    norm_num
  have h := congrArg (fun x : ReducedAlgebra => algebraMap ℚ ReducedAlgebra (1 / 16) * x)
    alpha_equation
  unfold thetaInReduced
  linear_combination (13 + alpha) * h - alpha * hScale

private noncomputable def fromReduced : ReducedAlgebra →ₐ[ℚ] CubicField :=
  AdjoinRoot.liftAlgHom reducedPolynomial (Algebra.ofId ℚ CubicField) reducedGenerator (by
    simpa [reducedPolynomial, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      sub_eq_add_neg, neg_mul, ← add_assoc] using reducedGenerator_equation)

private noncomputable def toReduced : CubicField →ₐ[ℚ] ReducedAlgebra :=
  AdjoinRoot.liftAlgHom (shortCubic (-1267 : ℚ) 17230) (Algebra.ofId ℚ ReducedAlgebra)
    thetaInReduced (by
      change (shortCubic (-1267 : ℚ) 17230).eval₂
        (AdjoinRoot.of reducedPolynomial) thetaInReduced = 0
      have h₁ : (AdjoinRoot.of reducedPolynomial) 1267 = (1267 : ReducedAlgebra) :=
        map_ofNat (AdjoinRoot.of reducedPolynomial) 1267
      have h₂ : (AdjoinRoot.of reducedPolynomial) 17230 = (17230 : ReducedAlgebra) :=
        map_ofNat (AdjoinRoot.of reducedPolynomial) 17230
      simpa [shortCubic, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_neg,
        eval₂_ofNat, h₁, h₂, sub_eq_add_neg, neg_mul, ← add_assoc] using thetaInReduced_equation)

@[simp] private theorem fromReduced_alpha : fromReduced alpha = reducedGenerator :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] private theorem toReduced_theta : toReduced theta = thetaInReduced :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private noncomputable def reducedEquiv : ReducedAlgebra ≃ₐ[ℚ] CubicField :=
  AlgEquiv.ofAlgHom fromReduced toReduced
    (AdjoinRoot.algHom_ext (by
      change fromReduced (toReduced theta) = theta
      rw [toReduced_theta, thetaInReduced]
      simpa only [map_sub, map_mul, map_pow, map_ofNat, fromReduced_alpha] using
        theta_eq_reducedGenerator.symm))
    (AdjoinRoot.algHom_ext (by
      change toReduced (fromReduced alpha) = alpha
      rw [fromReduced_alpha, reducedGenerator]
      simpa only [map_sub, map_mul, map_pow, map_ofNat, AlgHom.commutes, toReduced_theta] using
        alpha_eq_thetaInReduced.symm))

private noncomputable def reducedPowerBasis : PowerBasis ℚ CubicField :=
  (AdjoinRoot.powerBasis' reducedPolynomial_monic).map reducedEquiv

/-- The rational power basis of the reduced generator, indexed by its three powers. -/
noncomputable def reducedBasis : Basis (Fin 3) ℚ CubicField :=
  reducedPowerBasis.basis.reindex (finCongr reducedPolynomial_natDegree)

@[simp] theorem reducedBasis_apply (i : Fin 3) : reducedBasis i = reducedGenerator ^ (i : ℕ) := by
  have hgen : reducedPowerBasis.gen = reducedGenerator := fromReduced_alpha
  unfold reducedBasis
  rw [Basis.reindex_apply, reducedPowerBasis.basis_eq_pow, hgen]
  rfl

instance : NumberField CubicField where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.of_basis reducedBasis

private noncomputable def coordinates (u v w : ℚ) : CubicField :=
  u • (1 : CubicField) + v • reducedGenerator + w • reducedGenerator ^ 2

private theorem reducedBasis_repr_coordinates (u v w : ℚ) (i : Fin 3) :
    reducedBasis.repr (coordinates u v w) i = ![u, v, w] i := by
  have h : coordinates u v w = u • reducedBasis 0 + v • reducedBasis 1 +
      w • reducedBasis 2 := by
    simp [coordinates, reducedBasis_apply]
  rw [h]
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp

private theorem coordinates_mul_generator (u v w : ℚ) :
    coordinates u v w * reducedGenerator =
      coordinates (-170 * w) (u + 64 * w) (v + w) := by
  simp only [coordinates, Algebra.smul_def, mul_one, map_mul, map_add, map_neg, map_ofNat]
  linear_combination (algebraMap ℚ CubicField w) * reducedGenerator_equation

private theorem trace_coordinates (u v w : ℚ) :
    Algebra.trace ℚ CubicField (coordinates u v w) = 3 * u + v + 129 * w := by
  rw [Algebra.trace_eq_matrix_trace reducedBasis, Matrix.trace_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, reducedBasis_apply]
  change reducedBasis.repr (coordinates u v w * reducedGenerator ^ 0) 0 +
    reducedBasis.repr (coordinates u v w * reducedGenerator ^ 1) 1 +
    reducedBasis.repr (coordinates u v w * reducedGenerator ^ 2) 2 = _
  rw [pow_zero, mul_one, pow_one]
  have h₂ : coordinates u v w * reducedGenerator ^ 2 =
      coordinates (-170 * (v + w)) (-170 * w + 64 * (v + w)) (u + 64 * w + (v + w)) := by
    rw [pow_two, ← mul_assoc, coordinates_mul_generator, coordinates_mul_generator]
  rw [h₂, coordinates_mul_generator]
  rw [reducedBasis_repr_coordinates, reducedBasis_repr_coordinates, reducedBasis_repr_coordinates]
  change u + (u + 64 * w) + (u + 64 * w + (v + w)) = _
  ring

private def powerCoordinates : ℕ → ℚ × ℚ × ℚ
  | 0 => (1, 0, 0)
  | n + 1 =>
      let (u, v, w) := powerCoordinates n
      (-170 * w, u + 64 * w, v + w)

private theorem generator_pow_coordinates (n : ℕ) :
    reducedGenerator ^ n =
      coordinates (powerCoordinates n).1 (powerCoordinates n).2.1 (powerCoordinates n).2.2 := by
  induction n with
  | zero => simp [coordinates, powerCoordinates]
  | succ n ih => rw [pow_succ, ih, coordinates_mul_generator, powerCoordinates]

private theorem trace_generator_pow (n : ℕ) :
    Algebra.trace ℚ CubicField (reducedGenerator ^ n) =
      3 * (powerCoordinates n).1 + (powerCoordinates n).2.1 + 129 * (powerCoordinates n).2.2 := by
  rw [generator_pow_coordinates, trace_coordinates]

/-- The discriminant of the rational power basis of the reduced generator. -/
theorem reducedBasis_discriminant : Algebra.discr ℚ reducedBasis = 468892 := by
  have h :
      Algebra.traceMatrix ℚ reducedBasis = !![3, 1, 129; 1, 129, -317; 129, -317, 7769] := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    simp only [reducedBasis_apply, ← pow_add, trace_generator_pow]
    fin_cases i <;> fin_cases j <;> norm_num [powerCoordinates]
  rw [Algebra.discr_def, h, Matrix.det_fin_three]
  change (3 : ℚ) * 129 * 7769 - 3 * (-317) * (-317) - 1 * 1 * 7769 +
    1 * (-317) * 129 + 129 * 1 * (-317) - 129 * 129 * 129 = 468892
  norm_num

private theorem trace_coordinates_sq (u v w : ℚ) :
    Algebra.trace ℚ CubicField (coordinates u v w ^ 2) =
      3 * u ^ 2 + 2 * u * v + 129 * (v ^ 2 + 2 * u * w) - 634 * v * w + 7769 * w ^ 2 := by
  let a := reducedGenerator
  have h :
      coordinates u v w ^ 2 =
        u ^ 2 • a ^ 0 + (2 * u * v) • a ^ 1 + (v ^ 2 + 2 * u * w) • a ^ 2 +
          (2 * v * w) • a ^ 3 + w ^ 2 • a ^ 4 := by
    simp only [coordinates, a, Algebra.smul_def, map_pow, map_mul, map_add,
      map_ofNat]
    ring
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul, a, trace_generator_pow]
  norm_num [powerCoordinates]
  ring

private theorem trace_half_generator_sum_cu :
    Algebra.trace ℚ CubicField (coordinates 0 (1 / 2) (1 / 2) ^ 3) = 109075 / 2 := by
  let a := reducedGenerator
  have h :
      coordinates 0 (1 / 2) (1 / 2) ^ 3 =
        (1 / 8 : ℚ) • a ^ 3 + (3 / 8 : ℚ) • a ^ 4 +
          (3 / 8 : ℚ) • a ^ 5 + (1 / 8 : ℚ) • a ^ 6 := by
    simp only [coordinates, a, Algebra.smul_def, map_zero, map_div₀, map_one, map_ofNat]
    ring
  rw [h]
  simp only [map_add, map_smul, smul_eq_mul, a, trace_generator_pow]
  norm_num [powerCoordinates]

private theorem not_isIntegral_odd_half (n : ℤ) (h : ¬ 2 ∣ n) :
    ¬ IsIntegral ℤ ((n : ℚ) / 2) := by
  intro hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (z : ℚ) = (n : ℚ) / 2 at hz
  have hz₂ : (n : ℚ) = 2 * (z : ℚ) := by linear_combination -2 * hz
  exact h ⟨z, by exact_mod_cast hz₂⟩

/-- No nontrivial half of a vector with binary power-basis coordinates is integral. -/
theorem binary_half_integral {i j k : Fin 2}
    (h : IsIntegral ℤ
      (coordinates ((i : ℕ) / 2 : ℚ) ((j : ℕ) / 2 : ℚ) ((k : ℕ) / 2 : ℚ))) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  have hTrace := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) h
  have hTraceSq := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (h.pow 2)
  simp only [trace_coordinates] at hTrace
  simp only [trace_coordinates_sq] at hTraceSq
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨rfl, rfl, rfl⟩
  · exact False.elim (not_isIntegral_odd_half 129 (by decide) (by
      convert hTrace using 1
      norm_num))
  · exact False.elim (not_isIntegral_odd_half 1 (by decide) (by
      convert hTrace using 1
      norm_num))
  · have hTraceCu := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (h.pow 3)
    have hc : IsIntegral ℤ (109075 / 2 : ℚ) := by
      rw [← trace_half_generator_sum_cu]
      convert hTraceCu using 1
      norm_num
    exact False.elim (not_isIntegral_odd_half 109075 (by decide) hc)
  · exact False.elim (not_isIntegral_odd_half 3 (by decide) (by
      convert hTrace using 1
      norm_num))
  · exact False.elim (not_isIntegral_odd_half 4015 (by decide) (by
      convert hTraceSq using 1
      norm_num))
  · exact False.elim (not_isIntegral_odd_half 67 (by decide) (by
      convert hTraceSq using 1
      norm_num))
  · exact False.elim (not_isIntegral_odd_half 133 (by decide) (by
      convert hTrace using 1
      norm_num))

private noncomputable def integralIndexEquiv :
    Free.ChooseBasisIndex ℤ (𝓞 CubicField) ≃ Fin 3 :=
  (NumberField.integralBasis CubicField).indexEquiv reducedBasis

private noncomputable def fieldBasis : Basis (Fin 3) ℚ CubicField :=
  (NumberField.integralBasis CubicField).reindex integralIndexEquiv

private noncomputable def integralCoordinates (z : 𝓞 CubicField) (i : Fin 3) : ℤ :=
  (NumberField.RingOfIntegers.basis CubicField).repr z (integralIndexEquiv.symm i)

private theorem cast_integralCoordinates (z : 𝓞 CubicField) (i : Fin 3) :
    (integralCoordinates z i : ℚ) = fieldBasis.repr (algebraMap (𝓞 CubicField) CubicField z) i := by
  simp only [fieldBasis, Basis.repr_reindex, Finsupp.mapDomain_equiv_apply,
    NumberField.integralBasis_repr_apply, integralCoordinates]
  rfl

private noncomputable def reducedBasisInteger (j : Fin 3) : 𝓞 CubicField :=
  ⟨reducedBasis j, by
    rw [reducedBasis_apply]
    exact reducedGenerator_isIntegral.pow j.val⟩

private noncomputable def orderMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => integralCoordinates (reducedBasisInteger j) i

private theorem cast_orderMatrix :
    (Int.castRingHom ℚ).mapMatrix orderMatrix = fieldBasis.toMatrix reducedBasis := by
  ext i j
  rw [Basis.toMatrix_apply]
  exact cast_integralCoordinates (reducedBasisInteger j) i

private theorem orderMatrix_discriminant :
    orderMatrix.det ^ 2 * NumberField.discr CubicField = (468892 : ℤ) := by
  have hDet : (fieldBasis.toMatrix reducedBasis).det = (orderMatrix.det : ℚ) := by
    rw [← cast_orderMatrix, ← RingHom.map_det]
    rfl
  have hDisc : Algebra.discr ℚ fieldBasis = (NumberField.discr CubicField : ℚ) := by
    rw [fieldBasis, Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have h := Algebra.discr_of_matrix_vecMul fieldBasis (fieldBasis.toMatrix reducedBasis)
  rw [fieldBasis.toMatrix_map_vecMul, reducedBasis_discriminant, hDet, hDisc] at h
  exact_mod_cast h.symm

set_option maxRecDepth 100000 in
private theorem square_divisor_468892 {n : ℕ} (h : n ^ 2 ∣ 468892) : n = 1 ∨ n = 2 := by
  have hPrime : Nat.Prime 117223 := by norm_num
  have hNot : ¬ 117223 ∣ n := by
    intro hDvd
    exact (by decide : ¬ 117223 ^ 2 ∣ (468892 : ℕ))
      ((pow_dvd_pow_of_dvd hDvd 2).trans h)
  have hSmall : n ∣ 2 ^ 2 := (Nat.Prime.coprime_iff_not_dvd hPrime).2 hNot |>.symm
    |>.dvd_of_dvd_mul_right ((dvd_pow_self n (by decide : 2 ≠ 0)).trans h)
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hSmall
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact False.elim ((by decide : ¬ (2 ^ 2) ^ 2 ∣ (468892 : ℕ)) h)

private theorem orderMatrix_det_dvd_two : orderMatrix.det ∣ (2 : ℤ) := by
  have hInt : orderMatrix.det ^ 2 ∣ (468892 : ℤ) :=
    ⟨NumberField.discr CubicField, orderMatrix_discriminant.symm⟩
  have hNat : orderMatrix.det.natAbs ^ 2 ∣ 468892 := by
    simpa only [Int.natAbs_pow, show (468892 : ℤ).natAbs = 468892 by rfl] using
      Int.natAbs_dvd_natAbs.mpr hInt
  apply Int.natAbs_dvd_natAbs.mp
  rcases square_divisor_468892 hNat with h | h <;> simp [h]

private theorem denominator_two (z : 𝓞 CubicField) (i : Fin 3) :
    ∃ n : ℤ, 2 * reducedBasis.repr (algebraMap (𝓞 CubicField) CubicField z) i = n := by
  let M := fieldBasis.toMatrix reducedBasis
  let zK := algebraMap (𝓞 CubicField) CubicField z
  have hDet : M.det = (orderMatrix.det : ℚ) := by
    change (fieldBasis.toMatrix reducedBasis).det = _
    rw [← cast_orderMatrix, ← RingHom.map_det]
    rfl
  have hMul : M *ᵥ reducedBasis.repr zK = fieldBasis.repr zK :=
    Basis.toMatrix_mulVec_repr reducedBasis fieldBasis zK
  have hAdj : M.adjugate *ᵥ fieldBasis.repr zK = M.det • (reducedBasis.repr zK : Fin 3 → ℚ) := by
    rw [← hMul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hAdjCast : (Int.castRingHom ℚ).mapMatrix orderMatrix.adjugate = M.adjugate := by
    rw [RingHom.map_adjugate, cast_orderMatrix]
  have hCramer :
      (orderMatrix.det : ℚ) * reducedBasis.repr zK i =
        ((orderMatrix.adjugate *ᵥ integralCoordinates z) i : ℚ) := by
    rw [← hDet]
    have hi := congrFun hAdj i
    rw [Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi, ← hAdjCast]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
    apply Finset.sum_congr rfl
    intro j _
    rw [cast_integralCoordinates]
  obtain ⟨q, hq⟩ := orderMatrix_det_dvd_two
  refine ⟨q * (orderMatrix.adjugate *ᵥ integralCoordinates z) i, ?_⟩
  change (2 : ℚ) * reducedBasis.repr zK i = _
  have hqRat : (2 : ℚ) = (orderMatrix.det : ℚ) * (q : ℚ) := by exact_mod_cast hq
  rw [hqRat, Int.cast_mul, ← hCramer]
  ring

private def binaryResidue (a : ℤ) : Fin 2 :=
  ⟨(a % 2).toNat, by omega⟩

private theorem half_decompose (a : ℤ) :
    (a : ℚ) / 2 = ((a / 2 : ℤ) : ℚ) + ((binaryResidue a : ℕ) : ℚ) / 2 := by
  have hInt : 2 * (a / 2) + ((binaryResidue a : ℕ) : ℤ) = a := by
    change 2 * (a / 2) + ↑((a % 2).toNat) = a
    omega
  have hRat : 2 * ((a / 2 : ℤ) : ℚ) + ((binaryResidue a : ℕ) : ℚ) = (a : ℚ) := by
    exact_mod_cast hInt
  linarith only [hRat]

private theorem coordinates_add (u u' v v' w w' : ℚ) :
    coordinates (u + u') (v + v') (w + w') = coordinates u v w + coordinates u' v' w' := by
  simp only [coordinates, add_smul]
  abel

private theorem coordinates_int (a b c : ℤ) :
    IsIntegral ℤ (coordinates (a : ℚ) (b : ℚ) (c : ℚ)) := by
  simp only [coordinates, Algebra.smul_def, map_intCast, mul_one]
  exact ((isIntegral_intCast a).add ((isIntegral_intCast b).mul reducedGenerator_isIntegral)).add
    ((isIntegral_intCast c).mul (reducedGenerator_isIntegral.pow 2))

private theorem exists_integral_coordinates (z : CubicField) (h : IsIntegral ℤ z) :
    ∃ a b c : ℤ, z = coordinates (a : ℚ) (b : ℚ) (c : ℚ) := by
  let zInt : 𝓞 CubicField := ⟨z, h⟩
  obtain ⟨a, ha⟩ := denominator_two zInt 0
  obtain ⟨b, hb⟩ := denominator_two zInt 1
  obtain ⟨c, hc⟩ := denominator_two zInt 2
  change 2 * reducedBasis.repr z 0 = (a : ℚ) at ha
  change 2 * reducedBasis.repr z 1 = (b : ℚ) at hb
  change 2 * reducedBasis.repr z 2 = (c : ℚ) at hc
  have hRep₀ : reducedBasis.repr z 0 = (a : ℚ) / 2 := by linarith only [ha]
  have hRep₁ : reducedBasis.repr z 1 = (b : ℚ) / 2 := by linarith only [hb]
  have hRep₂ : reducedBasis.repr z 2 = (c : ℚ) / 2 := by linarith only [hc]
  have hRepresentation : z = coordinates ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) := by
    have hs := (reducedBasis.sum_repr z).symm
    rw [Fin.sum_univ_three, hRep₀, hRep₁, hRep₂] at hs
    simpa [coordinates, reducedBasis_apply] using hs
  have hSplit :
      coordinates ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2) =
        coordinates ((a / 2 : ℤ) : ℚ) ((b / 2 : ℤ) : ℚ) ((c / 2 : ℤ) : ℚ) +
        coordinates ((binaryResidue a : ℕ) / 2 : ℚ) ((binaryResidue b : ℕ) / 2 : ℚ)
          ((binaryResidue c : ℕ) / 2 : ℚ) := by
    rw [half_decompose a, half_decompose b, half_decompose c, coordinates_add]
  have hInt : IsIntegral ℤ (coordinates ((a : ℚ) / 2) ((b : ℚ) / 2) ((c : ℚ) / 2)) :=
    hRepresentation ▸ h
  rw [hSplit] at hInt
  have hHalf := hInt.sub (coordinates_int (a / 2) (b / 2) (c / 2))
  rw [add_sub_cancel_left] at hHalf
  obtain ⟨hr₀, hr₁, hr₂⟩ := binary_half_integral hHalf
  refine ⟨a / 2, b / 2, c / 2, ?_⟩
  rw [hRepresentation, hSplit, hr₀, hr₁, hr₂]
  simp [coordinates]

/-- The reduced generator generates the full ring of integers of the descent field. -/
theorem reducedGenerator_generates_integralClosure :
    Algebra.adjoin ℤ ({reducedGenerator} : Set CubicField) = integralClosure ℤ CubicField := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro a (rfl : a = reducedGenerator)
    exact reducedGenerator_isIntegral
  · intro z hz
    obtain ⟨a, b, c, h⟩ := exists_integral_coordinates z hz
    rw [h]
    let S := Algebra.adjoin ℤ ({reducedGenerator} : Set CubicField)
    have hGenerator : reducedGenerator ∈ S :=
      Algebra.subset_adjoin (Set.mem_singleton reducedGenerator)
    have hInt (n : ℤ) : (n : CubicField) ∈ S := S.intCast_mem n
    change coordinates (a : ℚ) (b : ℚ) (c : ℚ) ∈ S
    simp only [coordinates, Algebra.smul_def, map_intCast, mul_one]
    exact S.add_mem (S.add_mem (hInt a) (S.mul_mem (hInt b) hGenerator))
      (S.mul_mem (hInt c) (S.pow_mem hGenerator 2))

/-- The reduced generator in the full ring of integers. -/
noncomputable def reducedInteger : 𝓞 CubicField :=
  ⟨reducedGenerator, reducedGenerator_isIntegral⟩

@[simp] theorem reducedInteger_embed :
    algebraMap (𝓞 CubicField) CubicField reducedInteger = reducedGenerator := rfl

/-- The root used in the descent, represented in the ring of integers. -/
noncomputable def descentInteger : 𝓞 CubicField :=
  45 - 6 * reducedInteger - reducedInteger ^ 2

private theorem embed_int_injective :
    Function.Injective (algebraMap (𝓞 CubicField) CubicField) :=
  (IsFractionRing.injective (𝓞 CubicField) CubicField)

/-- Every integer of the descent field is an integer combination of the three powers. -/
theorem integral_power_coordinates (z : 𝓞 CubicField) :
    ∃ a b c : ℤ, z = (a : 𝓞 CubicField) + (b : 𝓞 CubicField) * reducedInteger +
      (c : 𝓞 CubicField) * reducedInteger ^ 2 := by
  obtain ⟨a, b, c, h⟩ := exists_integral_coordinates
    (algebraMap (𝓞 CubicField) CubicField z) z.property
  refine ⟨a, b, c, embed_int_injective ?_⟩
  simp only [map_add, map_mul, map_pow, map_intCast, reducedInteger_embed]
  simpa only [coordinates, Algebra.smul_def, map_intCast, mul_one] using h

theorem reducedInteger_equation :
    reducedInteger ^ 3 - reducedInteger ^ 2 - 64 * reducedInteger + 170 = 0 := by
  apply embed_int_injective
  simpa only [map_add, map_sub, map_pow, map_ofNat, map_mul, map_zero, reducedInteger_embed] using
    reducedGenerator_equation

theorem descentInteger_embed :
    algebraMap (𝓞 CubicField) CubicField descentInteger = theta := by
  simpa only [descentInteger, map_sub, map_pow, map_mul, map_ofNat, reducedInteger_embed] using
    theta_eq_reducedGenerator.symm

theorem reducedInteger_from_descentInteger :
    16 * reducedInteger = 850 - 23 * descentInteger - descentInteger ^ 2 := by
  apply embed_int_injective
  rw [map_mul, map_ofNat, map_sub, map_sub, map_mul, map_pow, descentInteger_embed]
  simp only [map_ofNat, reducedInteger]
  change 16 * reducedGenerator = _
  rw [reducedGenerator, reduction_scalar]
  ring

/-- The reduced cubic is the minimal polynomial of the integral generator. -/
theorem reducedInteger_minpoly : minpoly ℤ reducedInteger = reducedIntegralCubic := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  have hMin : minpoly ℚ reducedGenerator = reducedPolynomial := by
    have h : reducedEquiv alpha = reducedGenerator := fromReduced_alpha
    rw [← h, minpoly.algEquiv_eq, AdjoinRoot.minpoly_root reducedPolynomial_monic.ne_zero,
      reducedPolynomial_monic, inv_one, C_1, mul_one]
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ CubicField reducedInteger.isIntegral,
    reducedInteger_embed, hMin]
  simp [reducedIntegralCubic, reducedPolynomial, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.C_ofNat]

/-- The reduced generator gives a power presentation over the integers. -/
theorem reducedInteger_adjoin_eq_top :
    Algebra.adjoin ℤ ({reducedInteger} : Set (𝓞 CubicField)) = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨a, b, c, h⟩ := integral_power_coordinates z
  rw [h]
  let S := Algebra.adjoin ℤ ({reducedInteger} : Set (𝓞 CubicField))
  have ha : reducedInteger ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  exact S.add_mem (S.add_mem (S.intCast_mem a) (S.mul_mem (S.intCast_mem b) ha))
    (S.mul_mem (S.intCast_mem c) (S.pow_mem ha 2))

/-- The element with the indicated coordinates in the integral power basis. -/
noncomputable def reducedCombination (a b c : ℤ) : 𝓞 CubicField :=
  (a : 𝓞 CubicField) + (b : 𝓞 CubicField) * reducedInteger +
    (c : 𝓞 CubicField) * reducedInteger ^ 2

/-- The determinant giving the norm of an element in the reduced power basis. -/
def reducedCombinationNorm {R : Type*} [CommRing R] (a b c : R) : R :=
  a * ((a + 64 * c) * (a + b + 65 * c) - (64 * b - 106 * c) * (b + c)) +
    170 * c * (b * (a + b + 65 * c) - (64 * b - 106 * c) * c) -
    170 * (b + c) * (b * (b + c) - (a + 64 * c) * c)

private theorem leftMulMatrix_coordinates (a b c : ℚ) :
    Algebra.leftMulMatrix reducedBasis (coordinates a b c) =
      !![a, -170 * c, -170 * (b + c);
        b, a + 64 * c, -170 * c + 64 * (b + c);
        c, b + c, a + 64 * c + (b + c)] := by
  have h₂ : coordinates a b c * reducedGenerator ^ 2 =
      coordinates (-170 * (b + c)) (-170 * c + 64 * (b + c)) (a + 64 * c + (b + c)) := by
    rw [pow_two, ← mul_assoc, coordinates_mul_generator, coordinates_mul_generator]
  ext i j
  simp only [Algebra.leftMulMatrix_eq_repr_mul, reducedBasis_apply]
  fin_cases i <;> fin_cases j <;>
    simp [coordinates_mul_generator, h₂, reducedBasis_repr_coordinates, Matrix.cons_val]

private theorem norm_coordinates (a b c : ℚ) :
    Algebra.norm ℚ (coordinates a b c) = reducedCombinationNorm a b c := by
  rw [Algebra.norm_eq_matrix_det reducedBasis, leftMulMatrix_coordinates, Matrix.det_fin_three]
  change a * (a + 64 * c) * (a + 64 * c + (b + c)) -
      a * (-170 * c + 64 * (b + c)) * (b + c) -
      (-170 * c) * b * (a + 64 * c + (b + c)) +
      (-170 * c) * (-170 * c + 64 * (b + c)) * c +
      (-170 * (b + c)) * b * (b + c) -
      (-170 * (b + c)) * (a + 64 * c) * c = _
  unfold reducedCombinationNorm
  ring

/-- The integer norm of a relation witness is the displayed integer polynomial. -/
theorem reducedCombination_norm_eq (a b c : ℤ) :
    Algebra.norm ℤ (reducedCombination a b c) = reducedCombinationNorm a b c := by
  have hEmbed : algebraMap (𝓞 CubicField) CubicField (reducedCombination a b c) =
      coordinates (a : ℚ) (b : ℚ) (c : ℚ) := by
    simp only [reducedCombination, map_add, map_mul, map_pow, map_intCast, reducedInteger_embed,
      coordinates, Algebra.smul_def, mul_one]
  apply IsFractionRing.injective ℤ ℚ
  calc
    algebraMap ℤ ℚ (Algebra.norm ℤ (reducedCombination a b c)) =
        Algebra.norm ℚ (algebraMap (𝓞 CubicField) CubicField (reducedCombination a b c)) := by
      rw [← Algebra.intNorm_eq_norm]
      exact Algebra.algebraMap_intNorm (K := ℚ) (L := CubicField) _
    _ = reducedCombinationNorm (a : ℚ) (b : ℚ) (c : ℚ) := by
      rw [hEmbed]
      exact norm_coordinates _ _ _
    _ = algebraMap ℤ ℚ (reducedCombinationNorm a b c) := by simp [reducedCombinationNorm]

/-- The discriminant of the full ring of integers is 468892. -/
theorem field_discriminant : NumberField.discr CubicField = 468892 := by
  have hForward (i j : Fin 3) : IsIntegral ℤ (fieldBasis.toMatrix reducedBasis i j) := by
    rw [← cast_orderMatrix]
    exact isIntegral_intCast _
  have hReverse (i j : Fin 3) : IsIntegral ℤ (reducedBasis.toMatrix fieldBasis i j) := by
    let z := NumberField.RingOfIntegers.basis CubicField (integralIndexEquiv.symm j)
    have hz : fieldBasis j = algebraMap (𝓞 CubicField) CubicField z := by
      rw [fieldBasis, Basis.reindex_apply, NumberField.integralBasis_apply]
    have hint : IsIntegral ℤ (fieldBasis j) := by
      rw [hz]
      exact z.property
    obtain ⟨a, b, c, h⟩ := exists_integral_coordinates (fieldBasis j) hint
    rw [Basis.toMatrix_apply, h, reducedBasis_repr_coordinates]
    fin_cases i
    · exact isIntegral_intCast a
    · exact isIntegral_intCast b
    · exact isIntegral_intCast c
  have hDisc : Algebra.discr ℚ fieldBasis = (NumberField.discr CubicField : ℚ) := by
    rw [fieldBasis, Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  have h := Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral CubicField hForward hReverse
  rw [hDisc, reducedBasis_discriminant] at h
  exact_mod_cast h

private theorem field_dimension : finrank ℚ CubicField = 3 := by
  rw [Module.finrank_eq_card_basis reducedBasis, Fintype.card_fin]

/-- The cubic has three real roots, one in each of the indicated disjoint intervals. -/
theorem field_isTotallyReal : NumberField.IsTotallyReal CubicField := by
  classical
  let f (x : ℝ) := x ^ 3 - x ^ 2 - 64 * x + 170
  have hf : Continuous f := by unfold f; fun_prop
  have h₀ : (0 : ℝ) ∈ Set.Icc (f (-9)) (f (-8)) := by norm_num [f]
  have h₁ : (0 : ℝ) ∈ Set.Icc (f 3) (f 2) := by norm_num [f]
  have h₂ : (0 : ℝ) ∈ Set.Icc (f 6) (f 7) := by norm_num [f]
  obtain ⟨r₀, hr₀, hRoot₀⟩ :=
    intermediate_value_Icc (by norm_num : (-9 : ℝ) ≤ -8) hf.continuousOn h₀
  obtain ⟨r₁, hr₁, hRoot₁⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 3) hf.continuousOn h₁
  obtain ⟨r₂, hr₂, hRoot₂⟩ :=
    intermediate_value_Icc (by norm_num : (6 : ℝ) ≤ 7) hf.continuousOn h₂
  let roots : Fin 3 → ℝ := ![r₀, r₁, r₂]
  have hRoot (i : Fin 3) : f (roots i) = 0 := by
    fin_cases i
    · exact hRoot₀
    · exact hRoot₁
    · exact hRoot₂
  have hInjective : Function.Injective roots := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      have h₀₁ : r₀ < r₁ := lt_of_le_of_lt hr₀.2 (lt_of_lt_of_le (by norm_num) hr₁.1)
      have h₁₂ : r₁ < r₂ := lt_of_le_of_lt hr₁.2 (lt_of_lt_of_le (by norm_num) hr₂.1)
      change _ = _ at hij
      exact False.elim (by simp [roots, Matrix.cons_val] at hij; linarith)
  have hEval (i : Fin 3) :
      reducedPolynomial.eval₂ (Algebra.ofId ℚ ℝ) (roots i) = 0 := by
    simpa [f, reducedPolynomial, eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C,
      sub_eq_add_neg, neg_mul, add_assoc] using hRoot i
  let evalRoot (i : Fin 3) : ReducedAlgebra →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom reducedPolynomial (Algebra.ofId ℚ ℝ) (roots i) (hEval i)
  let realEmb (i : Fin 3) : CubicField →+* ℝ := ((evalRoot i).comp reducedEquiv.symm).toRingHom
  have hAt (i : Fin 3) : realEmb i reducedGenerator = roots i := by
    have hSym : reducedEquiv.symm reducedGenerator = alpha := by
      apply reducedEquiv.injective
      rw [reducedEquiv.apply_symm_apply]
      exact fromReduced_alpha.symm
    change evalRoot i (reducedEquiv.symm reducedGenerator) = roots i
    rw [hSym]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  let embeddings (i : Fin 3) :
      {φ : CubicField →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    ⟨Complex.ofRealHom.comp (realEmb i), by
      rw [NumberField.ComplexEmbedding.isReal_iff]
      apply RingHom.ext
      intro z
      change star ((realEmb i z : ℝ) : ℂ) = ((realEmb i z : ℝ) : ℂ)
      exact Complex.conj_ofReal _⟩
  have hEmb : Function.Injective embeddings := by
    intro i j hij
    have hAt' := congrArg (fun φ :
      {φ : CubicField →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} =>
        (φ.val reducedGenerator).re) hij
    apply hInjective
    change (Complex.ofRealHom (realEmb i reducedGenerator)).re =
      (Complex.ofRealHom (realEmb j reducedGenerator)).re at hAt'
    simpa only [Complex.ofRealHom_eq_coe, Complex.ofReal_re, hAt] using hAt'
  have hReal : 3 ≤ NumberField.InfinitePlace.nrRealPlaces CubicField := by
    rw [← NumberField.InfinitePlace.card_real_embeddings]
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective embeddings hEmb
  apply NumberField.nrComplexPlaces_eq_zero_iff.mp
  have hCard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank CubicField
  rw [field_dimension] at hCard
  omega

open scoped nonZeroDivisors

/-- Every ideal class has an integral representative of norm at most 152. -/
theorem class_has_representative_norm_le_152 (C : ClassGroup (𝓞 CubicField)) :
    ∃ I : (Ideal (𝓞 CubicField))⁰, ClassGroup.mk0 I = C ∧
      (I : Ideal (𝓞 CubicField)).absNorm ≤ 152 := by
  obtain ⟨I, hI, hBound⟩ := NumberField.exists_ideal_in_class_of_norm_le (K := CubicField) C
  have hComplex : NumberField.InfinitePlace.nrComplexPlaces CubicField = 0 :=
    NumberField.nrComplexPlaces_eq_zero_iff.mpr field_isTotallyReal
  rw [hComplex, field_dimension, field_discriminant] at hBound
  norm_num at hBound
  have hSqrt : Real.sqrt (468892 : ℝ) < 1377 / 2 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  have hLt : ((I : Ideal (𝓞 CubicField)).absNorm : ℝ) < 153 := by linarith only [hBound, hSqrt]
  exact ⟨I, hI, Nat.lt_succ_iff.mp (by exact_mod_cast hLt)⟩

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.reducedBasis_apply
#print axioms LeftToSolve.BSD.Curve234446.reducedGenerator_isIntegral
#print axioms LeftToSolve.BSD.Curve234446.reducedBasis_discriminant
#print axioms LeftToSolve.BSD.Curve234446.binary_half_integral
#print axioms LeftToSolve.BSD.Curve234446.reducedGenerator_generates_integralClosure
#print axioms LeftToSolve.BSD.Curve234446.integral_power_coordinates
#print axioms LeftToSolve.BSD.Curve234446.field_discriminant
#print axioms LeftToSolve.BSD.Curve234446.class_has_representative_norm_le_152
#print axioms LeftToSolve.BSD.Curve234446.reducedInteger_minpoly
#print axioms LeftToSolve.BSD.Curve234446.reducedCombination_norm_eq
