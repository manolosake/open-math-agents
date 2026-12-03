-- SPDX-License-Identifier: Apache-2.0
import ClassGroupRelationNorms234446
import RelationPolynomial234446

/-!
# Local divisibility certificates for the 234446.a1 principal relations

The two certificate identities give divisibility by the named factor
and show that every irreducible common divisor is associated to it.
The gcd can be a power of that factor at a ramified prime.
-/

namespace LeftToSolve.BSD.Curve234446

open NumberField Polynomial
open scoped NumberField

private structure RelationResidueWitness where
  gcdPower : ℕ
  cubicMultiplier : List ℤ
  elementMultiplier : List ℤ
  quotient : List ℤ

private def relationResidueRows : List (List RelationResidueWitness) :=
  [[⟨1, [], [1], [1]⟩, ⟨1, [], [1], [1]⟩, ⟨1, [], [1], [1]⟩],
   [⟨1, [14], [10, 14], [14, 18]⟩, ⟨1, [1], [29, 1], [12, 30]⟩, ⟨1, [29], [1, 29], [33, 58]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [], [52], [52]⟩],
   [⟨1, [1], [1, 1], [1, 1]⟩, ⟨1, [23], [6, 23], [1, 28]⟩, ⟨1, [37], [16, 37], [52, 52]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [2], [2, 2], [2, 4]⟩, ⟨1, [3], [3, 3], [2, 16]⟩, ⟨1, [10], [10, 10], [0, 22]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [3], [4, 2], [2, 1]⟩, ⟨1, [7], [10, 4], [0, 1]⟩, ⟨1, [2], [6, 11], [0, 1]⟩, ⟨1, [12], [2, 5], [2, 1]⟩],
   [⟨1, [2], [0, 12], [7, 2]⟩, ⟨1, [98], [0, 60], [32, 2]⟩, ⟨1, [14], [0, 106], [97, 2]⟩],
   [⟨1, [10], [5, 12], [7, 2]⟩, ⟨1, [68], [34, 73], [31, 2]⟩, ⟨1, [103], [120, 17], [86, 2]⟩],
   [⟨1, [1], [1, 1], [1, 1]⟩, ⟨1, [5], [5, 5], [7, 16]⟩, ⟨1, [128], [128, 128], [107, 136]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [5], [14, 6], [11, 2]⟩, ⟨1, [36], [9, 29], [37, 2]⟩, ⟨1, [82], [90, 98], [115, 2]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [3], [14, 3], [11, 16]⟩, ⟨1, [56], [95, 56], [46, 150]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [89], [89, 89], [50, 108]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [15], [11, 2], [14, 1]⟩, ⟨1, [89], [49, 20], [34, 1]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [], [11], [14]⟩, ⟨1, [], [39], [56]⟩],
   [⟨1, [1], [1, 1], [1, 1]⟩, ⟨1, [25], [23, 18], [3, 26]⟩, ⟨1, [21], [33, 7], [52, 50]⟩, ⟨1, [28], [76, 39], [3, 86]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [12], [3, 6], [7, 11]⟩, ⟨1, [18], [14, 9], [14, 17]⟩, ⟨1, [67], [39, 78], [77, 87]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [], [11], [14]⟩, ⟨1, [], [67], [98]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [1], [7, 14], [6, 2]⟩, ⟨1, [4], [42, 41], [17, 2]⟩, ⟨1, [27], [33, 13], [13, 2]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [], [3], [2]⟩, ⟨1, [102], [36, 34], [109, 136]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [5], [10, 8], [9, 16]⟩, ⟨1, [12], [18, 4], [24, 26]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [], [3], [2]⟩, ⟨1, [32], [40, 37], [40, 2]⟩, ⟨1, [31], [76, 59], [36, 2]⟩],
   [⟨1, [2], [13, 2], [4, 16]⟩, ⟨1, [28], [2, 28], [9, 28]⟩, ⟨1, [44], [18, 44], [7, 52]⟩],
   [⟨1, [2], [1, 10], [7, 2]⟩, ⟨1, [25], [27, 2], [9, 2]⟩, ⟨1, [13], [22, 9], [5, 2]⟩],
   [⟨1, [33], [0, 33], [46, 52]⟩, ⟨1, [41], [0, 41], [21, 138]⟩],
   [⟨1, [], [2], [3]⟩, ⟨1, [3], [0, 16], [7, 27]⟩, ⟨1, [23], [0, 80], [13, 135]⟩],
   [⟨1, [], [10], [10]⟩, ⟨1, [15], [30, 15], [47, 58]⟩],
   [⟨1, [1], [1, 1], [1, 1]⟩, ⟨1, [60], [56, 60], [17, 88]⟩, ⟨1, [7], [116, 7], [94, 150]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [17], [33, 9], [20, 4]⟩, ⟨1, [52], [37, 96], [25, 4]⟩, ⟨1, [140], [64, 116], [126, 4]⟩],
   [⟨1, [1], [1, 1], [1, 1]⟩, ⟨1, [2], [14, 11], [12, 28]⟩, ⟨1, [12], [19, 4], [33, 50]⟩, ⟨1, [95], [59, 68], [17, 106]⟩],
   [⟨2, [], [1], [0, 1]⟩, ⟨1, [21], [52, 52], [16, 1]⟩, ⟨1, [73], [6, 6], [46, 1]⟩],
   [⟨1, [], [1], [1]⟩, ⟨1, [], [5], [8]⟩, ⟨1, [], [63], [74]⟩]]

/-- The coefficients of the reduced cubic in increasing degree order. -/
def cubicCoefficients : List ℤ := [170, -64, -1, 1]

private def RelationNormWitness.coefficients (w : RelationNormWitness) : List ℤ :=
  [w.constant, w.linear, w.quadratic]

/-- Integral representatives for the coefficients of a label's residue polynomial. -/
def SmallPrimeLabel.factorCoefficients : SmallPrimeLabel → List ℤ
  | .linear _ r => [-(r : ℤ), 1]
  | .higher p => if p = 3 then cubicCoefficients else if p = 5 then [1, 4, 1] else [8, 8, 1]

theorem cubicPolynomial_eq (p : ℕ) :
    RelationPolynomial.asPolynomial (ZMod p) cubicCoefficients =
      (minpoly ℤ reducedInteger).map (Int.castRingHom (ZMod p)) := by
  rw [reducedInteger_minpoly]
  simp [cubicCoefficients, RelationPolynomial.asPolynomial, reducedIntegralCubic,
    map_ofNat]
  ring

theorem factorPolynomial_eq (label : SmallPrimeLabel) :
    RelationPolynomial.asPolynomial (ZMod label.rationalPrime) label.factorCoefficients =
      label.factorPolynomial := by
  cases label with
  | linear p r =>
    change RelationPolynomial.asPolynomial (ZMod p) [-(r : ℤ), 1] = X - C (r : ZMod p)
    simp only [RelationPolynomial.asPolynomial, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      map_neg, map_one, mul_zero, add_zero, mul_one]
    rw [sub_eq_add_neg, add_comm]
  | higher p =>
    by_cases hThree : p = 3
    · subst p
      change RelationPolynomial.asPolynomial (ZMod 3) cubicCoefficients = reducedCubicMod 3
      rw [reducedCubicMod, ← reducedInteger_minpoly]
      exact cubicPolynomial_eq 3
    · change RelationPolynomial.asPolynomial (ZMod p)
        (if p = 3 then cubicCoefficients else if p = 5 then [1, 4, 1] else [8, 8, 1]) = higherFactor p
      rw [if_neg hThree, higherFactor, if_neg hThree]
      by_cases hFive : p = 5 <;>
        simp [hFive, RelationPolynomial.asPolynomial, map_ofNat] <;> ring

private noncomputable def RelationNormWitness.polynomial (w : RelationNormWitness) : ℤ[X] :=
  RelationPolynomial.asPolynomial ℤ w.coefficients

private theorem aeval_witnessPolynomial (w : RelationNormWitness) :
    aeval reducedInteger w.polynomial = w.element := by
  simp [RelationNormWitness.polynomial, RelationNormWitness.coefficients,
    RelationPolynomial.asPolynomial, RelationNormWitness.element, reducedCombination]
  ring

private def residueWitnessChecked (w : RelationNormWitness) (f : ℕ × ℕ)
    (r : RelationResidueWitness) : Bool :=
  match smallPrimeLabels[f.1]? with
  | none => false
  | some label =>
    let q := label.factorCoefficients
    let p := label.rationalPrime
    let beta := w.coefficients
    RelationPolynomial.congruent p
      (RelationPolynomial.add (RelationPolynomial.mul r.cubicMultiplier cubicCoefficients)
        (RelationPolynomial.mul r.elementMultiplier beta))
      (RelationPolynomial.pow q r.gcdPower) &&
      RelationPolynomial.congruent p beta (RelationPolynomial.mul q r.quotient)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem relationResidueRows_checked :
    ∀ i : Fin relationNormWitnesses.length,
      let w := relationNormWitnesses.get i
      let rs := relationResidueRows[i.val]?.getD []
      rs.length = w.factorPowers.length ∧
        (List.zipWith (residueWitnessChecked w) w.factorPowers rs).all id = true := by
  decide +kernel

private theorem residueWitness_identities {w : RelationNormWitness} {f : ℕ × ℕ}
    {label : SmallPrimeLabel} {r : RelationResidueWitness}
    (hLabel : smallPrimeLabels[f.1]? = some label)
    (hCheck : residueWitnessChecked w f r = true) :
    let p := label.rationalPrime
    let red := Int.castRingHom (ZMod p)
    let U := RelationPolynomial.asPolynomial (ZMod p) r.cubicMultiplier
    let V := RelationPolynomial.asPolynomial (ZMod p) r.elementMultiplier
    let Q := label.factorPolynomial
    U * (minpoly ℤ reducedInteger).map red + V * w.polynomial.map red = Q ^ r.gcdPower ∧
      Q ∣ w.polynomial.map red := by
  simp only [residueWitnessChecked, hLabel, Bool.and_eq_true] at hCheck
  have hB := RelationPolynomial.eq_of_congruent label.rationalPrime _ _ hCheck.1
  have hD := RelationPolynomial.eq_of_congruent label.rationalPrime _ _ hCheck.2
  have hMap := RelationPolynomial.asPolynomial_map ℤ (ZMod label.rationalPrime)
    (Int.castRingHom (ZMod label.rationalPrime)) w.coefficients
  change w.polynomial.map _ = _ at hMap
  simp only [RelationPolynomial.asPolynomial_add, RelationPolynomial.asPolynomial_mul,
    RelationPolynomial.asPolynomial_pow, factorPolynomial_eq, cubicPolynomial_eq, ← hMap] at hB hD
  exact ⟨hB, _, hD⟩

private theorem residueWitness_at (i : Fin relationNormWitnesses.length)
    (j : Fin (relationNormWitnesses.get i).factorPowers.length) :
    ∃ r, residueWitnessChecked (relationNormWitnesses.get i)
      ((relationNormWitnesses.get i).factorPowers.get j) r = true := by
  let w := relationNormWitnesses.get i
  let rs := relationResidueRows[i.val]?.getD []
  let checks := List.zipWith (residueWitnessChecked w) w.factorPowers rs
  have h := relationResidueRows_checked i
  have hj : j.val < rs.length := h.1.symm ▸ j.isLt
  have hJChecks : j.val < checks.length := by
    rw [show checks.length = min w.factorPowers.length rs.length from List.length_zipWith]
    exact lt_min j.isLt hj
  have hMem : checks[j.val] ∈ checks := List.getElem_mem hJChecks
  have hTrue := List.all_eq_true.mp h.2 _ hMem
  change checks[j.val] = true at hTrue
  rw [show checks[j.val] = residueWitnessChecked w (w.factorPowers.get j) rs[j.val] by
    simp only [checks, List.getElem_zipWith, List.get_eq_getElem]] at hTrue
  exact ⟨rs[j.val], hTrue⟩

/-- Each factor entry gives the unique prime above its rational prime containing the element. -/
theorem relationWitness_prime_mem_and_unique (i : Fin relationNormWitnesses.length)
    (j : Fin (relationNormWitnesses.get i).factorPowers.length) :
    let w := relationNormWitnesses.get i
    let f := w.factorPowers.get j
    let k : Fin smallPrimeLabels.length := ⟨f.1, (relationWitness_indices i f (List.get_mem _ j)).1⟩
    let P := (smallPrimeIdealAt k).val
    let p := (smallPrimeLabels.get k).rationalPrime
    w.element ∈ P ∧ ∀ R : Ideal (𝓞 CubicField), R.IsPrime →
      R.LiesOver (Ideal.span {(p : ℤ)}) → w.element ∈ R → R = P := by
  intro w f k P p
  let label := smallPrimeLabels.get k
  obtain ⟨hp, hQ, hP⟩ := smallPrimeIdealAt_factor k
  have : Fact p.Prime := ⟨hp⟩
  let Q : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨label.factorPolynomial, hQ⟩
  have hP' : P = ((reducedPrimeEquiv p).symm Q).val := hP
  have hLabel : smallPrimeLabels[f.1]? = some label :=
    List.getElem?_eq_getElem k.isLt
  obtain ⟨r, hCert⟩ := residueWitness_at i j
  obtain ⟨hBezout, hDvd⟩ := residueWitness_identities hLabel hCert
  constructor
  · rw [hP', ← aeval_witnessPolynomial]
    exact (mem_reducedPrimeFactor_iff Q w.polynomial).mpr hDvd
  · intro R hPrime hOver hR
    let R' := Ideal.primesOver.mk (p := Ideal.span {(p : ℤ)}) R
    let q := reducedPrimeEquiv p R'
    have hEq : (reducedPrimeEquiv p).symm q = R' := (reducedPrimeEquiv p).symm_apply_apply R'
    have hMem : aeval reducedInteger w.polynomial ∈ ((reducedPrimeEquiv p).symm q).val := by
      rwa [hEq, aeval_witnessPolynomial]
    have hOnly := unique_reducedPrimeFactor_of_bezout Q w.polynomial hBezout q hMem
    rw [hP', ← hOnly, hEq]

private theorem smallPrimeLabel_degree_pos (label : SmallPrimeLabel) : 0 < label.residueDegree := by
  cases label with
  | linear => exact Nat.zero_lt_one
  | higher p =>
    change 0 < (if p = 3 then 3 else 2)
    split <;> decide

set_option maxRecDepth 100000 in
private theorem recordedValuations_checked :
    ∀ (i : Fin relationNormWitnesses.length) (j : RelationFactorIndex i),
      let w := relationNormWitnesses.get i
      let f := w.factorPowers.get j
      let label := smallPrimeLabels.get (relationFactorLabelIndex i j)
      let n := label.residueDegree * f.2
      label.rationalPrime ^ n ∣ w.signedNorm.natAbs ∧
        ¬ label.rationalPrime ^ (n + 1) ∣ w.signedNorm.natAbs := by
  decide +kernel

/-- The exponent in each recorded prime power is its multiplicity in the principal ideal. -/
theorem relationWitness_prime_multiplicity (i : Fin relationNormWitnesses.length)
    (j : RelationFactorIndex i) :
    let w := relationNormWitnesses.get i
    let P := (smallPrimeIdealAt (relationFactorLabelIndex i j)).val
    multiplicity P (Ideal.span {w.element}) = (w.factorPowers.get j).2 := by
  intro w P
  let label := smallPrimeLabels.get (relationFactorLabelIndex i j)
  let p := label.rationalPrime
  let e := (w.factorPowers.get j).2
  obtain ⟨hp, hq, hP⟩ := smallPrimeIdealAt_factor (relationFactorLabelIndex i j)
  have : Fact p.Prime := ⟨hp⟩
  let Q : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨label.factorPolynomial, hq⟩
  have hNormP : P.absNorm = p ^ label.residueDegree := smallPrimeIdealAt_absNorm _
  have hP' : P = ((reducedPrimeEquiv p).symm Q).val := hP
  have hDegree : Q.val.natDegree = label.residueDegree := by
    have heq : p ^ Q.val.natDegree = p ^ label.residueDegree :=
      (norm_reducedPrimeFactor p Q).symm.trans ((congrArg Ideal.absNorm hP').symm.trans hNormP)
    exact Nat.pow_right_injective hp.two_le heq
  have hNZ : w.element ≠ 0 := by
    intro h
    apply relationWitness_fieldNorm_ne_zero i
    change Algebra.norm ℤ w.element = 0
    rw [h, Algebra.norm_zero]
  have hB : aeval reducedInteger w.polynomial ≠ 0 := by rwa [aeval_witnessPolynomial]
  have hLocal := (relationWitness_prime_mem_and_unique i j).2
  have hUnique (R : RingOfIntegers.monicFactorsMod reducedInteger p)
      (hMem : aeval reducedInteger w.polynomial ∈ ((reducedPrimeEquiv p).symm R).val) : R = Q := by
    let R' := (reducedPrimeEquiv p).symm R
    rw [aeval_witnessPolynomial] at hMem
    have hEq : R'.val = P := hLocal R'.val R'.property.1 R'.property.2 hMem
    exact (reducedPrimeEquiv p).symm.injective (Subtype.ext (hEq.trans hP'))
  have hNormNZ : w.signedNorm.natAbs ≠ 0 := by
    intro h
    exact relationWitness_fieldNorm_ne_zero i ((relationWitness_fieldNorm i).trans (Int.natAbs_eq_zero.mp h))
  have hVal : padicValNat p (Ideal.span {w.element}).absNorm = label.residueDegree * e := by
    rw [Ideal.absNorm_span_singleton, relationWitness_fieldNorm i]
    have hRecorded := recordedValuations_checked i j
    have hLe := (padicValNat_dvd_iff_le hNormNZ).mp hRecorded.1
    have hLt := not_le.mp (mt (padicValNat_dvd_iff_le hNormNZ).mpr hRecorded.2)
    exact Nat.le_antisymm (Nat.le_of_lt_succ hLt) hLe
  have hMultiplicity := principalIdeal_norm_valuation_of_unique Q w.polynomial hB hUnique
  rw [aeval_witnessPolynomial, ← hP', hVal, hDegree] at hMultiplicity
  exact Nat.eq_of_mul_eq_mul_left (smallPrimeLabel_degree_pos label) hMultiplicity.symm

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.relationResidueRows_checked
#print axioms LeftToSolve.BSD.Curve234446.relationWitness_prime_mem_and_unique
#print axioms LeftToSolve.BSD.Curve234446.relationWitness_prime_multiplicity
