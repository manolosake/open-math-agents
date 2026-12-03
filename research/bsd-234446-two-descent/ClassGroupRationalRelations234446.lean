-- SPDX-License-Identifier: Apache-2.0
import ClassGroupPrincipalRelations234446

/-!
# Rational prime relations for the 234446.a1 descent field

The product of residue polynomial powers is checked modulo each rational
prime. The Kummer–Dedekind theorem gives the ideal exponents, and the
absolute norm checks that the factors account for the whole principal ideal.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField Polynomial UniqueFactorizationMonoid
open scoped NumberField

/-- A rational prime and its factors in the prime ideal table. -/
structure RationalPrimeRelation where
  prime : ℕ
  factorPowers : List (ℕ × ℕ)

def rationalPrimeRelations : List RationalPrimeRelation :=
  [⟨2, [(0, 2), (1, 1)]⟩,
   ⟨3, [(2, 1)]⟩,
   ⟨5, [(3, 1), (4, 1)]⟩,
   ⟨11, [(5, 1), (6, 1)]⟩,
   ⟨17, [(8, 1), (9, 1), (10, 1)]⟩,
   ⟨29, [(13, 1), (14, 1), (15, 1)]⟩,
   ⟨53, [(19, 1), (20, 1), (21, 1)]⟩,
   ⟨59, [(22, 1), (23, 1), (24, 1)]⟩,
   ⟨89, [(27, 1), (28, 1), (29, 1)]⟩,
   ⟨109, [(32, 1), (33, 1), (34, 1)]⟩,
   ⟨137, [(36, 1), (37, 1), (38, 1)]⟩,
   ⟨139, [(39, 1), (40, 1), (41, 1)]⟩,
   ⟨151, [(43, 1), (44, 1), (45, 1)]⟩]

theorem rationalPrimeRelations_length : rationalPrimeRelations.length = 13 := rfl

abbrev RationalRelationIndex := Fin rationalPrimeRelations.length

abbrev RationalFactorIndex (i : RationalRelationIndex) :=
  Fin (rationalPrimeRelations.get i).factorPowers.length

set_option maxRecDepth 100000 in
private theorem rationalIndices_checked : ∀ (i : RationalRelationIndex) (j : RationalFactorIndex i),
    ((rationalPrimeRelations.get i).factorPowers.get j).1 < smallPrimeLabels.length := by
  decide +kernel

/-- The table index of one rational relation factor. -/
def rationalFactorLabelIndex (i : RationalRelationIndex) (j : RationalFactorIndex i) :
    Fin smallPrimeLabels.length :=
  ⟨((rationalPrimeRelations.get i).factorPowers.get j).1, rationalIndices_checked i j⟩

private def rationalLabel (i : RationalRelationIndex) (j : RationalFactorIndex i) : SmallPrimeLabel :=
  smallPrimeLabels.get (rationalFactorLabelIndex i j)

def rationalFactorExponent (i : RationalRelationIndex) (j : RationalFactorIndex i) : ℕ :=
  ((rationalPrimeRelations.get i).factorPowers.get j).2

private def rationalPolynomialFactors (i : RationalRelationIndex) : List (List ℤ) :=
  List.ofFn fun j : RationalFactorIndex i =>
    RelationPolynomial.pow (rationalLabel i j).factorCoefficients (rationalFactorExponent i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem rationalRows_checked : ∀ i : RationalRelationIndex,
    let r := rationalPrimeRelations.get i
    r.prime.Prime ∧
      (List.ofFn fun j : RationalFactorIndex i =>
        (rationalLabel i j).idealNorm ^ rationalFactorExponent i j).prod = r.prime ^ 3 ∧
      (∀ j : RationalFactorIndex i, (rationalLabel i j).rationalPrime = r.prime) ∧
      (∀ j k : RationalFactorIndex i, j ≠ k → rationalFactorLabelIndex i j ≠ rationalFactorLabelIndex i k) ∧
      (∀ j : RationalFactorIndex i, RelationPolynomial.congruent (rationalLabel i j).rationalPrime
        cubicCoefficients ((rationalPolynomialFactors i).foldr RelationPolynomial.mul [1]) = true) := by
  decide +kernel

private theorem polynomial_listProduct (R : Type*) [CommRing R] (fs : List (List ℤ)) :
    RelationPolynomial.asPolynomial R (fs.foldr RelationPolynomial.mul [1]) =
      (fs.map (RelationPolynomial.asPolynomial R)).prod := by
  induction fs with
  | nil => simp [RelationPolynomial.asPolynomial]
  | cons f fs ih => simp [ih]

private theorem rationalPolynomial_factor_dvd (i : RationalRelationIndex) (j : RationalFactorIndex i) :
    let label := rationalLabel i j
    label.factorPolynomial ^ rationalFactorExponent i j ∣
      (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod label.rationalPrime)) := by
  let label := rationalLabel i j
  let p := label.rationalPrime
  have h := (rationalRows_checked i).2.2.2.2 j
  have hPoly := RelationPolynomial.eq_of_congruent p _ _ h
  change label.factorPolynomial ^ rationalFactorExponent i j ∣
    (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod p))
  rw [cubicPolynomial_eq p, polynomial_listProduct, rationalPolynomialFactors,
    List.map_ofFn, List.prod_ofFn] at hPoly
  simp only [Function.comp_apply, RelationPolynomial.asPolynomial_pow] at hPoly
  rw [hPoly, ← factorPolynomial_eq label]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

/-- The actual power of the prime ideal in one rational relation entry. -/
noncomputable def rationalFactorIdealPower (i : RationalRelationIndex) (j : RationalFactorIndex i) :
    Ideal (𝓞 CubicField) :=
  (smallPrimeIdealAt (rationalFactorLabelIndex i j)).val ^ rationalFactorExponent i j

private theorem rationalFactorIdealPower_dvd (i : RationalRelationIndex) (j : RationalFactorIndex i) :
    rationalFactorIdealPower i j ∣ Ideal.span {((rationalPrimeRelations.get i).prime : 𝓞 CubicField)} := by
  let label := rationalLabel i j
  let p := label.rationalPrime
  let A : Ideal ℤ := Ideal.span {(p : ℤ)}
  let I : Ideal (𝓞 CubicField) := Ideal.span {(p : 𝓞 CubicField)}
  obtain ⟨hp, hq, hEq⟩ := smallPrimeIdealAt_factor (rationalFactorLabelIndex i j)
  have : Fact p.Prime := ⟨hp⟩
  let q : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨label.factorPolynomial, hq⟩
  let P := (reducedPrimeEquiv p).symm q
  have : P.val.IsPrime := P.property.1
  have : P.val.LiesOver A := P.property.2
  have hP : (smallPrimeIdealAt (rationalFactorLabelIndex i j)).val = P.val := hEq
  let G := (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod p))
  have hG : G ≠ 0 := map_monic_ne_zero (minpoly.monic reducedInteger.isIntegral)
  have hqPrime : Prime q.val :=
    ((Polynomial.mem_normalizedFactors_iff hG).mp (Multiset.mem_toFinset.mp q.property)).1.prime
  have hDvd : q.val ^ rationalFactorExponent i j ∣ G := rationalPolynomial_factor_dvd i j
  have hLe := (FiniteMultiplicity.of_prime_left hqPrime hG).pow_dvd_iff_le_multiplicity.mp hDvd
  have hExp : ¬p ∣ RingOfIntegers.exponent reducedInteger := by
    rw [RingOfIntegers.exponent_eq_one_iff.mpr reducedInteger_adjoin_eq_top]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hRam : P.val.ramificationIdx ℤ = multiplicity q.val G :=
    NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply' hExp q.property
  have hMap : A.map (algebraMap ℤ (𝓞 CubicField)) = I := by simp [A, I, Ideal.map_span]
  have hI : I ≠ ⊥ := by simpa [I] using (show p ≠ 0 from hp.ne_zero)
  have hMapNZ : A.map (algebraMap ℤ (𝓞 CubicField)) ≠ ⊥ := by rwa [hMap]
  rw [← hRam, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity A P.val hMapNZ, hMap] at hLe
  have hDiv : P.val ^ rationalFactorExponent i j ∣ I :=
    dvd_trans (pow_dvd_pow _ hLe) (pow_multiplicity_dvd _ _)
  have hBase : p = (rationalPrimeRelations.get i).prime := (rationalRows_checked i).2.2.1 j
  unfold rationalFactorIdealPower
  rw [hP, ← hBase]
  exact hDiv

private theorem rationalFactorIdealPower_pairwise (i : RationalRelationIndex) :
    Pairwise fun j k : RationalFactorIndex i =>
      IsRelPrime (rationalFactorIdealPower i j) (rationalFactorIdealPower i k) := by
  intro j k hjk
  let U := smallPrimeIdealAt (rationalFactorLabelIndex i j)
  let V := smallPrimeIdealAt (rationalFactorLabelIndex i k)
  have hRel : IsRelPrime U.val V.val := by
    apply U.property.1.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hDvd
    have hEq : U.val = V.val := associated_iff_eq.mp
      (U.property.1.irreducible.associated_of_dvd V.property.1.irreducible hDvd)
    exact (rationalRows_checked i).2.2.2.1 j k hjk (smallPrimeIdealAt_injective (Subtype.ext hEq))
  exact hRel.pow

private theorem rationalSpan_absNorm (p : ℕ) :
    (Ideal.span {(p : 𝓞 CubicField)}).absNorm = p ^ 3 := by
  rw [show (p : 𝓞 CubicField) = reducedCombination (p : ℤ) 0 0 by simp [reducedCombination],
    Ideal.absNorm_span_singleton, reducedCombination_norm_eq]
  have h : reducedCombinationNorm (p : ℤ) 0 0 = (p : ℤ) ^ 3 := by
    simp [reducedCombinationNorm]
    ring
  rw [h, Int.natAbs_pow, Int.natAbs_natCast]

/-- The rational prime generates exactly the certified prime-ideal product. -/
theorem rationalPrimeRelation_span_eq_prod (i : RationalRelationIndex) :
    Ideal.span {((rationalPrimeRelations.get i).prime : 𝓞 CubicField)} =
      ∏ j, rationalFactorIdealPower i j := by
  let p := (rationalPrimeRelations.get i).prime
  let I : Ideal (𝓞 CubicField) := Ideal.span {(p : 𝓞 CubicField)}
  let S : Ideal (𝓞 CubicField) := ∏ j, rationalFactorIdealPower i j
  have hDiv : S ∣ I :=
    Fintype.prod_dvd_of_isRelPrime (rationalFactorIdealPower_pairwise i) (rationalFactorIdealPower_dvd i)
  have hNormI : I.absNorm = p ^ 3 := rationalSpan_absNorm p
  have hNormS : S.absNorm = p ^ 3 := by
    have hCert := (rationalRows_checked i).2.1
    rw [List.prod_ofFn] at hCert
    change Ideal.absNorm (∏ j, rationalFactorIdealPower i j) = p ^ 3
    rw [map_prod]
    refine (Finset.prod_congr rfl fun j _ => ?_).trans hCert
    simp only [rationalFactorIdealPower, map_pow, smallPrimeIdealAt_absNorm, rationalLabel]
  have hNZ : I.absNorm ≠ 0 := by
    rw [hNormI]
    exact pow_ne_zero _ (rationalRows_checked i).1.ne_zero
  exact ideal_eq_of_dvd_of_absNorm_eq hDiv (hNormI.trans hNormS.symm) hNZ

/-- Each rational prime contributes the corresponding relation in the class group. -/
theorem rationalPrimeRelation_classProduct_eq_one (i : RationalRelationIndex) :
    ∏ j : RationalFactorIndex i,
      smallPrimeClassAt (rationalFactorLabelIndex i j) ^ rationalFactorExponent i j = 1 :=
  classProduct_eq_one_of_span_eq_prod _ _ _ (rationalPrimeRelation_span_eq_prod i)

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.rationalPrimeRelation_span_eq_prod
#print axioms LeftToSolve.BSD.Curve234446.rationalPrimeRelation_classProduct_eq_one
