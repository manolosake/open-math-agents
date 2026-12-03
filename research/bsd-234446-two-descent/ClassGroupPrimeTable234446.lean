-- SPDX-License-Identifier: Apache-2.0
import ClassGroup234446
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Finite prime table for the 234446.a1 class group

Linear factors are found by evaluating the cubic on every residue at each
prime up to 152. Higher-degree factors of norm at most 152 only occur at
the few primes whose squares are at most 152.
-/

namespace LeftToSolve.BSD.Curve234446

open Polynomial NumberField
open scoped NumberField nonZeroDivisors

private def cubicValue (r : ℤ) : ℤ :=
  r ^ 3 - r ^ 2 - 64 * r + 170

/-- Roots of the reduced cubic at the rational primes up to 152. -/
def smallRootTable : List (ℕ × List ℕ) :=
  [(2, [0, 1]), (3, []), (5, [0]), (7, []), (11, [9]), (13, [11]),
   (17, [0, 6, 12]), (19, [4]), (23, [2]), (29, [12, 19, 28]), (31, [18]),
   (37, []), (41, []), (43, [10]), (47, [19]), (53, [1, 8, 45]),
   (59, [15, 20, 25]), (61, []), (67, []), (71, []), (73, [18]), (79, [48]),
   (83, []), (89, [52, 59, 68]), (97, []), (101, [68]), (103, []),
   (107, [69]), (109, [17, 32, 61]), (113, [106]), (127, []), (131, []),
   (137, [32, 43, 63]), (139, [58, 102, 119]), (149, [91]), (151, [53, 105, 145])]

/-- Listed residues for a given rational prime. -/
def listedRoots (p : ℕ) : List ℕ :=
  ((smallRootTable.find? fun rec => rec.1 == p).map Prod.snd).getD []

set_option maxRecDepth 200000 in
private theorem smallRootTable_has_every_prime :
    ∀ p : Fin 153, p.val.Prime ↔ p.val ∈ smallRootTable.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 18000000 in
private theorem smallRootTable_check :
    ∀ (p : Fin 153) (r : Fin p.val), p.val.Prime →
      (cubicValue (r.val : ℤ) % (p.val : ℤ) = 0 ↔ r.val ∈ listedRoots p.val) := by
  decide +kernel

theorem smallRootTable_prime_iff {p : ℕ} (hp : p ≤ 152) :
    p.Prime ↔ p ∈ smallRootTable.map Prod.fst :=
  smallRootTable_has_every_prime ⟨p, by omega⟩

theorem smallRootTable_eval_iff {p r : ℕ} (hp : p.Prime) (hpB : p ≤ 152) (hr : r < p) :
    cubicValue (r : ℤ) % (p : ℤ) = 0 ↔ r ∈ listedRoots p :=
  smallRootTable_check ⟨p, by omega⟩ ⟨r, hr⟩ hp

/-- There are 43 linear factors in the checked table. -/
theorem count_small_linear_factors :
    (smallRootTable.map (fun rec => rec.2.length)).sum = 43 := by decide +kernel

private theorem reducedIntegralCubic_monic : reducedIntegralCubic.Monic := by
  rw [reducedIntegralCubic]
  exact monic_X_pow_add degree_quadratic_lt

/-- Reduce the minimal polynomial of the integral generator at the given prime. -/
noncomputable def reducedCubicMod (p : ℕ) : (ZMod p)[X] :=
  reducedIntegralCubic.map (Int.castRingHom (ZMod p))

private theorem reducedCubicMod_ne_zero {p : ℕ} [Fact p.Prime] :
    reducedCubicMod p ≠ 0 :=
  (reducedIntegralCubic_monic.map _).ne_zero

private theorem reducedCubicMod_natDegree {p : ℕ} [Fact p.Prime] :
    (reducedCubicMod p).natDegree = 3 := by
  rw [reducedCubicMod, reducedIntegralCubic_monic.natDegree_map]
  unfold reducedIntegralCubic
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_quadratic_le.trans_lt (by decide)

private theorem factor_iff {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]} :
    q ∈ RingOfIntegers.monicFactorsMod reducedInteger p ↔
      Irreducible q ∧ q.Monic ∧ q ∣ reducedCubicMod p := by
  rw [RingOfIntegers.monicFactorsMod, reducedInteger_minpoly, Multiset.mem_toFinset]
  exact Polynomial.mem_normalizedFactors_iff reducedCubicMod_ne_zero

private theorem eval_reducedCubicMod (p : ℕ) (r : ZMod p) :
    (reducedCubicMod p).eval r = r ^ 3 - r ^ 2 - 64 * r + 170 := by
  simp [reducedCubicMod, reducedIntegralCubic, sub_eq_add_neg, add_assoc]

/-- A linear factor occurs precisely at a residue from the checked table. -/
theorem small_linear_factor_iff {p : ℕ} [Fact p.Prime] (hp : p ≤ 152) (r : ZMod p) :
    X - C r ∈ RingOfIntegers.monicFactorsMod reducedInteger p ↔ r.val ∈ listedRoots p := by
  rw [factor_iff]
  simp only [irreducible_X_sub_C, monic_X_sub_C, true_and, dvd_iff_isRoot, IsRoot.def]
  rw [eval_reducedCubicMod]
  have hCast : ((cubicValue (r.val : ℤ)) : ZMod p) =
      r ^ 3 - r ^ 2 - 64 * r + 170 := by
    simp only [cubicValue, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_ofNat]
  rw [← hCast, CharP.intCast_eq_zero_iff, Int.dvd_iff_emod_eq_zero]
  exact smallRootTable_eval_iff (Fact.out : p.Prime) hp (ZMod.val_lt r)

private theorem factor_degree_bounds {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq : q ∈ RingOfIntegers.monicFactorsMod reducedInteger p) :
    1 ≤ q.natDegree ∧ q.natDegree ≤ 3 := by
  obtain ⟨hIrr, _, hDiv⟩ := factor_iff.mp hq
  exact ⟨Nat.succ_le_iff.mpr hIrr.natDegree_pos,
    (natDegree_le_of_dvd hDiv reducedCubicMod_ne_zero).trans (le_of_eq reducedCubicMod_natDegree)⟩

/-- Any factor with norm at most 152 lies above a rational prime at most 152. -/
theorem small_factor_prime_bound {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq : q ∈ RingOfIntegers.monicFactorsMod reducedInteger p)
    (hNorm : p ^ q.natDegree ≤ 152) : p ≤ 152 := by
  have hDeg := (factor_degree_bounds hq).1
  have hDvd : p ∣ p ^ q.natDegree := dvd_pow_self p (by omega)
  exact (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) hDvd).trans hNorm

private theorem irreducible_of_table_empty {p : ℕ} [Fact p.Prime] (hp : p ≤ 152)
    (hEmpty : listedRoots p = []) : Irreducible (reducedCubicMod p) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [reducedCubicMod_natDegree]
  · intro r hr
    have hFactor : X - C r ∈ RingOfIntegers.monicFactorsMod reducedInteger p :=
      factor_iff.mpr ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr hr⟩
    simpa [hEmpty] using (small_linear_factor_iff hp r).mp hFactor

/-- A monic linear factor of small norm is represented by a residue in the table. -/
theorem small_factor_linear_shape {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq : q ∈ RingOfIntegers.monicFactorsMod reducedInteger p)
    (hNorm : p ^ q.natDegree ≤ 152) (hDegree : q.natDegree = 1) :
    ∃ r : ZMod p, r.val ∈ listedRoots p ∧ q = X - C r := by
  let r := -q.coeff 0
  have hqEq : q = X - C r := by
    simpa [r, sub_eq_add_neg] using (factor_iff.mp hq).2.1.eq_X_add_C hDegree
  refine ⟨r, (small_linear_factor_iff (small_factor_prime_bound hq hNorm) r).mp ?_, hqEq⟩
  rwa [← hqEq]

private noncomputable def quadratic {F : Type*} [Semiring F] (b c : F) : F[X] :=
  X ^ 2 + (C b * X + C c)

private theorem quadratic_monic {F : Type*} [Field F] (b c : F) : (quadratic b c).Monic :=
  monic_X_pow_add degree_linear_lt

private theorem quadratic_natDegree {F : Type*} [Field F] (b c : F) : (quadratic b c).natDegree = 2 := by
  unfold quadratic
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact natDegree_linear_le.trans_lt (by decide)

private theorem quadratic_irreducible {F : Type*} [Field F] {b c : F}
    (h : ∀ x : F, x ^ 2 + b * x + c ≠ 0) : Irreducible (quadratic b c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [quadratic_natDegree]
  · intro x hx
    exact h x (by simpa [quadratic, IsRoot.def, add_assoc] using hx)

private theorem reducedCubicMod_formula (p : ℕ) :
    reducedCubicMod p = X ^ 3 + (C (-(1 : ZMod p)) * X ^ 2 +
      C (-(64 : ZMod p)) * X + C (170 : ZMod p)) := by
  simp [reducedCubicMod, reducedIntegralCubic, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.C_ofNat]

private theorem cubic_at_two : reducedCubicMod 2 = X ^ 2 * (X - C 1) := by
  rw [reducedCubicMod_formula, show (-(64 : ZMod 2)) = 0 by decide,
    show (170 : ZMod 2) = 0 by decide]
  simp only [map_neg, C_1, C_0, zero_mul, add_zero]
  ring

private theorem cubic_at_five : reducedCubicMod 5 = X * quadratic (4 : ZMod 5) 1 := by
  rw [reducedCubicMod_formula, show (-(1 : ZMod 5)) = 4 by decide,
    show (-(64 : ZMod 5)) = 1 by decide, show (170 : ZMod 5) = 0 by decide]
  simp only [quadratic, C_1, C_0, one_mul, add_zero]
  ring

private theorem cubic_at_eleven : reducedCubicMod 11 =
    (X - C 9) * quadratic (8 : ZMod 11) 8 := by
  rw [reducedCubicMod_formula, show (170 : ZMod 11) = -72 by decide]
  simp only [quadratic, map_neg, C_1, C_ofNat]
  ring

private theorem quadratic_five_irreducible : Irreducible (quadratic (4 : ZMod 5) 1) := by
  have h : ∀ x : ZMod 5, x ^ 2 + 4 * x + 1 ≠ 0 := by decide +kernel
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact quadratic_irreducible h

private theorem quadratic_eleven_irreducible : Irreducible (quadratic (8 : ZMod 11) 8) := by
  have h : ∀ x : ZMod 11, x ^ 2 + 8 * x + 8 ≠ 0 := by decide +kernel
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact quadratic_irreducible h

private theorem cannot_dvd_linear {F : Type*} [Field F] {q : F[X]} (h : 2 ≤ q.natDegree)
    (r : F) : ¬ q ∣ X - C r := by
  intro hDiv
  have hDeg := natDegree_le_of_dvd hDiv (monic_X_sub_C r).ne_zero
  rw [natDegree_X_sub_C] at hDeg
  omega

/-- The candidate factor of degree at least two at an exceptional prime. -/
noncomputable def higherFactor (p : ℕ) : (ZMod p)[X] :=
  if p = 3 then reducedCubicMod p else
    if p = 5 then X ^ 2 + (C 4 * X + C 1) else X ^ 2 + (C 8 * X + C 8)

/-- The only higher-degree factors of norm at most 152 occur at 3, 5 and 11. -/
theorem small_factor_higher_shape {p : ℕ} [Fact p.Prime] {q : (ZMod p)[X]}
    (hq : q ∈ RingOfIntegers.monicFactorsMod reducedInteger p)
    (hNorm : p ^ q.natDegree ≤ 152) (hDegree : 2 ≤ q.natDegree) :
    (p = 3 ∨ p = 5 ∨ p = 11) ∧ q = higherFactor p := by
  have hp : p.Prime := Fact.out
  have hSq : p ^ 2 ≤ 152 := (pow_le_pow_right₀ hp.one_lt.le hDegree).trans hNorm
  have hSmall : p ≤ 12 := by
    by_contra! h
    have hPow : 13 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hCases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
    interval_cases p <;> (try norm_num at hp) <;> decide
  obtain ⟨hIrr, hMonic, hDiv⟩ := factor_iff.mp hq
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · rw [cubic_at_two] at hDiv
    rcases hIrr.prime.dvd_mul.mp hDiv with h | h
    · exact ((cannot_dvd_linear hDegree (0 : ZMod 2))
        (by simpa using hIrr.prime.dvd_of_dvd_pow h)).elim
    · exact (cannot_dvd_linear hDegree 1 h).elim
  · have h := irreducible_of_table_empty (p := 3) (by decide) (by decide)
    have hEq : q = reducedCubicMod 3 :=
      eq_of_monic_of_associated hMonic (reducedIntegralCubic_monic.map _)
      (hIrr.associated_of_dvd h hDiv)
    exact ⟨Or.inl rfl, by simpa [higherFactor] using hEq⟩
  · rw [cubic_at_five] at hDiv
    have h := (hIrr.prime.dvd_mul.mp hDiv).resolve_left
      (fun hX => cannot_dvd_linear hDegree (0 : ZMod 5) (by simpa using hX))
    have hEq := eq_of_monic_of_associated hMonic (quadratic_monic _ _)
      (hIrr.associated_of_dvd quadratic_five_irreducible h)
    exact ⟨Or.inr (Or.inl rfl), by simpa [higherFactor, quadratic] using hEq⟩
  · have h := irreducible_of_table_empty (p := 7) (by decide) (by decide)
    have hEq : q = reducedCubicMod 7 :=
      eq_of_monic_of_associated hMonic (reducedIntegralCubic_monic.map _)
      (hIrr.associated_of_dvd h hDiv)
    rw [hEq, reducedCubicMod_natDegree] at hNorm
    norm_num at hNorm
  · rw [cubic_at_eleven] at hDiv
    have h := (hIrr.prime.dvd_mul.mp hDiv).resolve_left (cannot_dvd_linear hDegree 9)
    have hEq := eq_of_monic_of_associated hMonic (quadratic_monic _ _)
      (hIrr.associated_of_dvd quadratic_eleven_irreducible h)
    exact ⟨Or.inr (Or.inr rfl), by simpa [higherFactor, quadratic] using hEq⟩

private theorem higherFactor_mem_and_norm {p : ℕ} [Fact p.Prime]
    (hp : p = 3 ∨ p = 5 ∨ p = 11) :
    higherFactor p ∈ RingOfIntegers.monicFactorsMod reducedInteger p ∧
      p ^ (higherFactor p).natDegree ≤ 152 := by
  rcases hp with rfl | rfl | rfl
  · have hMem : reducedCubicMod 3 ∈ RingOfIntegers.monicFactorsMod reducedInteger 3 :=
      factor_iff.mpr ⟨irreducible_of_table_empty (by decide) (by decide),
        reducedIntegralCubic_monic.map _, dvd_rfl⟩
    exact ⟨by simpa [higherFactor] using hMem, by simp [higherFactor, reducedCubicMod_natDegree]⟩
  · have hMem : quadratic (4 : ZMod 5) 1 ∈ RingOfIntegers.monicFactorsMod reducedInteger 5 :=
      factor_iff.mpr ⟨quadratic_five_irreducible, quadratic_monic _ _, ⟨X, by
        rw [cubic_at_five, mul_comm]⟩⟩
    refine ⟨by simpa [higherFactor, quadratic] using hMem, ?_⟩
    change 5 ^ (quadratic (4 : ZMod 5) 1).natDegree ≤ 152
    rw [quadratic_natDegree]
    decide
  · have hMem : quadratic (8 : ZMod 11) 8 ∈ RingOfIntegers.monicFactorsMod reducedInteger 11 :=
      factor_iff.mpr ⟨quadratic_eleven_irreducible, quadratic_monic _ _, ⟨X - C 9, by
        rw [cubic_at_eleven, mul_comm]⟩⟩
    refine ⟨by simpa [higherFactor, quadratic] using hMem, ?_⟩
    change 11 ^ (quadratic (8 : ZMod 11) 8).natDegree ≤ 152
    rw [quadratic_natDegree]
    decide

/-- A residue label for a prime ideal below the Minkowski bound. -/
inductive SmallPrimeLabel
  | linear (p residue : ℕ)
  | higher (p : ℕ)
  deriving DecidableEq

/-- The rational prime underneath the labeled ideal. -/
def SmallPrimeLabel.rationalPrime : SmallPrimeLabel → ℕ
  | .linear p _ | .higher p => p

/-- The residual degree of a table entry. -/
def SmallPrimeLabel.residueDegree : SmallPrimeLabel → ℕ
  | .linear _ _ => 1
  | .higher p => if p = 3 then 3 else 2

/-- The absolute norm recorded by the residue label. -/
def SmallPrimeLabel.idealNorm (label : SmallPrimeLabel) : ℕ :=
  label.rationalPrime ^ label.residueDegree

/-- The residue polynomial represented by the label. -/
noncomputable def SmallPrimeLabel.factorPolynomial (label : SmallPrimeLabel) :
    (ZMod label.rationalPrime)[X] :=
  match label with
  | .linear p r => X - C (r : ZMod p)
  | .higher p => higherFactor p

/-- The list of low-norm prime labels in increasing rational-prime order. -/
def smallPrimeLabels : List SmallPrimeLabel :=
  smallRootTable.flatMap fun (p, rs) =>
    rs.map (SmallPrimeLabel.linear p) ++
      (if p = 3 ∨ p = 5 ∨ p = 11 then [SmallPrimeLabel.higher p] else [])

theorem smallPrimeLabels_length : smallPrimeLabels.length = 46 := by decide +kernel

private def labelValid : SmallPrimeLabel → Prop
  | .linear p r => p.Prime ∧ p ≤ 152 ∧ r < p ∧ r ∈ listedRoots p
  | .higher p => p.Prime ∧ (p = 3 ∨ p = 5 ∨ p = 11)

private instance (q : SmallPrimeLabel) : Decidable (labelValid q) := by
  cases q <;> unfold labelValid <;> infer_instance

set_option maxRecDepth 100000 in
private theorem every_label_valid : ∀ i : Fin smallPrimeLabels.length,
    labelValid (smallPrimeLabels.get i) := by decide +kernel

private theorem linear_label_mem {p r : ℕ} (h : r ∈ listedRoots p) :
    SmallPrimeLabel.linear p r ∈ smallPrimeLabels := by
  unfold listedRoots at h
  cases hFind : smallRootTable.find? (fun rec => rec.1 == p) with
  | none => simp [hFind] at h
  | some found =>
    obtain ⟨p', rs⟩ := found
    have hTable : (p', rs) ∈ smallRootTable := List.mem_of_find?_eq_some hFind
    have hSelf : p' = p := by
      have he := List.find?_some hFind
      exact beq_iff_eq.mp he
    subst p'
    have hRoot : r ∈ rs := by simpa [hFind] using h
    exact List.mem_flatMap.mpr
      ⟨(p, rs), hTable, List.mem_append_left _ (List.mem_map.mpr ⟨r, hRoot, rfl⟩)⟩

private theorem higher_label_mem {p : ℕ} (h : p = 3 ∨ p = 5 ∨ p = 11) :
    SmallPrimeLabel.higher p ∈ smallPrimeLabels := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- The prime ideals of the descent field of norm at most 152. -/
abbrev SmallPrimeIdeal :=
  {P : Ideal (𝓞 CubicField) // Prime P ∧ P.absNorm ≤ 152}

private noncomputable def smallIdealOfFactor {p : ℕ} [Fact p.Prime]
    (Q : RingOfIntegers.monicFactorsMod reducedInteger p)
    (hN : p ^ Q.val.natDegree ≤ 152) : SmallPrimeIdeal := by
  let P := (reducedPrimeEquiv p).symm Q
  have hNorm : P.val.absNorm = p ^ Q.val.natDegree := norm_reducedPrimeFactor p Q
  have hNonzero : P.val ≠ ⊥ := by
    intro h
    exact (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      (hNorm.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))
  exact ⟨P.val, Ideal.prime_of_isPrime hNonzero P.property.1, hNorm.trans_le hN⟩

private theorem linear_residue_val {p r : ℕ} (h : r < p) :
    (r : ZMod p).val = r := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

private noncomputable def smallIdealOfLabel (label : SmallPrimeLabel)
    (hValid : labelValid label) : SmallPrimeIdeal := by
  cases label with
  | linear p r =>
    have : Fact p.Prime := ⟨hValid.1⟩
    have hFactor : X - C (r : ZMod p) ∈ RingOfIntegers.monicFactorsMod reducedInteger p :=
      (small_linear_factor_iff hValid.2.1 (r : ZMod p)).mpr (by
        rw [linear_residue_val hValid.2.2.1]
        exact hValid.2.2.2)
    refine smallIdealOfFactor ⟨X - C (r : ZMod p), hFactor⟩ ?_
    change p ^ (X - C (r : ZMod p)).natDegree ≤ 152
    simpa only [natDegree_X_sub_C, pow_one] using hValid.2.1
  | higher p =>
    have : Fact p.Prime := ⟨hValid.1⟩
    have h := higherFactor_mem_and_norm hValid.2
    exact smallIdealOfFactor ⟨higherFactor p, h.1⟩ h.2

/-- The small prime ideal represented by the indicated entry of the table. -/
noncomputable def smallPrimeIdealAt (i : Fin smallPrimeLabels.length) : SmallPrimeIdeal :=
  smallIdealOfLabel (smallPrimeLabels.get i) (every_label_valid i)

private theorem smallIdealOfLabel_factor (label : SmallPrimeLabel) (h : labelValid label) :
    ∃ hp : label.rationalPrime.Prime,
      letI : Fact label.rationalPrime.Prime := ⟨hp⟩
      ∃ hq : label.factorPolynomial ∈ RingOfIntegers.monicFactorsMod reducedInteger
          label.rationalPrime,
        (smallIdealOfLabel label h).val =
          ((reducedPrimeEquiv label.rationalPrime).symm ⟨label.factorPolynomial, hq⟩).val := by
  cases label with
  | linear p r =>
    refine ⟨h.1, ?_⟩
    have : Fact p.Prime := ⟨h.1⟩
    have hq : X - C (r : ZMod p) ∈ RingOfIntegers.monicFactorsMod reducedInteger p :=
      (small_linear_factor_iff h.2.1 (r : ZMod p)).mpr (by
        rw [linear_residue_val h.2.2.1]
        exact h.2.2.2)
    exact ⟨hq, rfl⟩
  | higher p =>
    refine ⟨h.1, ?_⟩
    have : Fact p.Prime := ⟨h.1⟩
    exact ⟨(higherFactor_mem_and_norm h.2).1, rfl⟩

/-- The table ideal corresponds to the irreducible polynomial encoded in its label. -/
theorem smallPrimeIdealAt_factor (i : Fin smallPrimeLabels.length) :
    let label := smallPrimeLabels.get i
    ∃ hp : label.rationalPrime.Prime,
      letI : Fact label.rationalPrime.Prime := ⟨hp⟩
      ∃ hq : label.factorPolynomial ∈ RingOfIntegers.monicFactorsMod reducedInteger
          label.rationalPrime,
        (smallPrimeIdealAt i).val =
          ((reducedPrimeEquiv label.rationalPrime).symm ⟨label.factorPolynomial, hq⟩).val :=
  smallIdealOfLabel_factor _ _

private theorem smallIdealOfLabel_absNorm (label : SmallPrimeLabel) (h : labelValid label) :
    (smallIdealOfLabel label h).val.absNorm = label.idealNorm := by
  cases label with
  | linear p r =>
    have : Fact p.Prime := ⟨h.1⟩
    have hFactor : X - C (r : ZMod p) ∈ RingOfIntegers.monicFactorsMod reducedInteger p :=
      (small_linear_factor_iff h.2.1 (r : ZMod p)).mpr (by
        rw [linear_residue_val h.2.2.1]
        exact h.2.2.2)
    change ((reducedPrimeEquiv p).symm ⟨X - C (r : ZMod p), hFactor⟩).val.absNorm = p ^ 1
    rw [norm_reducedPrimeFactor, natDegree_X_sub_C]
  | higher p =>
    have : Fact p.Prime := ⟨h.1⟩
    have hFactor := (higherFactor_mem_and_norm h.2).1
    change ((reducedPrimeEquiv p).symm ⟨higherFactor p, hFactor⟩).val.absNorm =
      p ^ (if p = 3 then 3 else 2)
    rw [norm_reducedPrimeFactor]
    rcases h.2 with h3 | h5 | h11
    · subst p
      simp [higherFactor, reducedCubicMod_natDegree]
    · subst p
      change 5 ^ (quadratic (4 : ZMod 5) 1).natDegree = 5 ^ 2
      rw [quadratic_natDegree]
    · subst p
      change 11 ^ (quadratic (8 : ZMod 11) 8).natDegree = 11 ^ 2
      rw [quadratic_natDegree]

/-- The numeric norm attached to a table row is the norm of its actual prime ideal. -/
theorem smallPrimeIdealAt_absNorm (i : Fin smallPrimeLabels.length) :
    (smallPrimeIdealAt i).val.absNorm = (smallPrimeLabels.get i).idealNorm :=
  smallIdealOfLabel_absNorm _ _

private theorem smallIdealOfLabel_under_norm (label : SmallPrimeLabel) (h : labelValid label) :
    ((smallIdealOfLabel label h).val.under ℤ).absNorm = label.rationalPrime := by
  let p := label.rationalPrime
  obtain ⟨hp, hq, hEq⟩ := smallIdealOfLabel_factor label h
  have : Fact p.Prime := ⟨hp⟩
  let Q : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨label.factorPolynomial, hq⟩
  let P := (reducedPrimeEquiv p).symm Q
  have : P.val.LiesOver (Ideal.span {(p : ℤ)}) := P.property.2
  have hP : (smallIdealOfLabel label h).val = P.val := hEq
  change ((smallIdealOfLabel label h).val.under ℤ).absNorm = p
  rw [hP, ← P.val.over_def (Ideal.span {(p : ℤ)}), Ideal.absNorm_apply,
    Submodule.cardQuot_apply, Int.card_ideal_quot]

/-- Extending rational prime ideals distinguishes rows lying above different primes. -/
theorem smallPrimeIdealAt_under_norm (i : Fin smallPrimeLabels.length) :
    ((smallPrimeIdealAt i).val.under ℤ).absNorm = (smallPrimeLabels.get i).rationalPrime :=
  smallIdealOfLabel_under_norm _ _

private theorem label_eq_of_ideal_eq {a b : SmallPrimeLabel} (ha : labelValid a) (hb : labelValid b)
    (h : (smallIdealOfLabel a ha).val = (smallIdealOfLabel b hb).val) : a = b := by
  have hPrime := congrArg (fun I : Ideal (𝓞 CubicField) => (I.under ℤ).absNorm) h
  simp only [smallIdealOfLabel_under_norm] at hPrime
  obtain ⟨hp, _, _⟩ := smallIdealOfLabel_factor a ha
  have hNorm := congrArg Ideal.absNorm h
  simp only [smallIdealOfLabel_absNorm, SmallPrimeLabel.idealNorm, ← hPrime] at hNorm
  have hDegree := Nat.pow_right_injective hp.two_le hNorm
  cases a with
  | linear p r =>
    cases b with
    | linear q s =>
      change p = q at hPrime
      subst q
      obtain ⟨_, hF₁, hI₁⟩ := smallIdealOfLabel_factor (.linear p r) ha
      obtain ⟨_, hF₂, hI₂⟩ := smallIdealOfLabel_factor (.linear p s) hb
      have : Fact p.Prime := ⟨ha.1⟩
      let Q₁ : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨X - C (r : ZMod p), hF₁⟩
      let Q₂ : RingOfIntegers.monicFactorsMod reducedInteger p := ⟨X - C (s : ZMod p), hF₂⟩
      have hP : ((reducedPrimeEquiv p).symm Q₁).val = ((reducedPrimeEquiv p).symm Q₂).val :=
        hI₁.symm.trans (h.trans hI₂)
      have hQ := (reducedPrimeEquiv p).symm.injective (Subtype.ext hP)
      have hEval := congrArg (fun q : RingOfIntegers.monicFactorsMod reducedInteger p => q.val.eval 0) hQ
      change (X - C (r : ZMod p)).eval 0 = (X - C (s : ZMod p)).eval 0 at hEval
      have hRes : (r : ZMod p) = (s : ZMod p) := by simpa using hEval
      have hNat := (linear_residue_val ha.2.2.1).symm.trans
        ((congrArg ZMod.val hRes).trans (linear_residue_val hb.2.2.1))
      exact congrArg (SmallPrimeLabel.linear p) hNat
    | higher q =>
      change 1 = (if q = 3 then 3 else 2) at hDegree
      split at hDegree <;> omega
  | higher p =>
    cases b with
    | linear q s =>
      change (if p = 3 then 3 else 2) = 1 at hDegree
      split at hDegree <;> omega
    | higher q => exact congrArg SmallPrimeLabel.higher hPrime

set_option maxRecDepth 100000 in
private theorem smallPrimeLabels_nodup : smallPrimeLabels.Nodup := by decide +kernel

/-- Different rows represent distinct prime ideals. -/
theorem smallPrimeIdealAt_injective : Function.Injective smallPrimeIdealAt := by
  intro i j h
  apply smallPrimeLabels_nodup.injective_get
  exact label_eq_of_ideal_eq (every_label_valid i) (every_label_valid j) (congrArg Subtype.val h)

private theorem smallPrimeIdealAt_label {i : Fin smallPrimeLabels.length} {label : SmallPrimeLabel}
    (h : smallPrimeLabels.get i = label) (hValid : labelValid label) :
    smallPrimeIdealAt i = smallIdealOfLabel label hValid := by
  subst label
  rfl

/-- The table covers every prime ideal of norm at most 152. -/
theorem smallPrimeIdealAt_surjective : Function.Surjective smallPrimeIdealAt := by
  intro P
  let p := (P.val.under ℤ).absNorm
  have : P.val.IsPrime := Ideal.isPrime_of_prime P.property.1
  have : NeZero P.val := ⟨P.property.1.ne_zero⟩
  have hp : p.Prime := Nat.absNorm_under_prime P.val
  have : Fact p.Prime := ⟨hp⟩
  have : P.val.LiesOver (Ideal.span {(p : ℤ)}) := Int.liesOver_span_absNorm P.val
  let P' := Ideal.primesOver.mk (p := Ideal.span {(p : ℤ)}) P.val
  let Q := reducedPrimeEquiv p P'
  have hNorm : p ^ Q.val.natDegree ≤ 152 := by
    have h := norm_reducedPrimeFactor p Q
    rw [show (reducedPrimeEquiv p).symm Q = P' from (reducedPrimeEquiv p).symm_apply_apply P'] at h
    exact h.symm.trans_le P.property.2
  have hPrimeBound := small_factor_prime_bound Q.property hNorm
  have hDegree := (factor_degree_bounds Q.property).1
  by_cases hOne : Q.val.natDegree = 1
  · obtain ⟨r, hr, hq⟩ := small_factor_linear_shape Q.property hNorm hOne
    obtain ⟨i, hGet⟩ := List.mem_iff_get.mp (linear_label_mem hr)
    have hVal : labelValid (SmallPrimeLabel.linear p r.val) :=
      ⟨hp, hPrimeBound, ZMod.val_lt r, hr⟩
    refine ⟨i, ?_⟩
    rw [smallPrimeIdealAt_label hGet hVal]
    apply Subtype.ext
    change ((reducedPrimeEquiv p).symm
        (⟨X - C (r.val : ZMod p), _⟩ : RingOfIntegers.monicFactorsMod reducedInteger p)).val = P.val
    have hSame :
        (⟨X - C (r.val : ZMod p), by simpa only [ZMod.natCast_zmod_val, ← hq] using Q.property⟩ :
          RingOfIntegers.monicFactorsMod reducedInteger p) = Q :=
      Subtype.ext (by simpa only [ZMod.natCast_zmod_val] using hq.symm)
    rw [hSame, show (reducedPrimeEquiv p).symm Q = P' from (reducedPrimeEquiv p).symm_apply_apply P']

  · have hTwo : 2 ≤ Q.val.natDegree := by omega
    obtain ⟨hCases, hq⟩ := small_factor_higher_shape Q.property hNorm hTwo
    obtain ⟨i, hGet⟩ := List.mem_iff_get.mp (higher_label_mem hCases)
    have hVal : labelValid (SmallPrimeLabel.higher p) := ⟨hp, hCases⟩
    refine ⟨i, ?_⟩
    rw [smallPrimeIdealAt_label hGet hVal]
    apply Subtype.ext
    change ((reducedPrimeEquiv p).symm
        (⟨higherFactor p, _⟩ : RingOfIntegers.monicFactorsMod reducedInteger p)).val = P.val
    have hSame :
        (⟨higherFactor p, (higherFactor_mem_and_norm hCases).1⟩ :
          RingOfIntegers.monicFactorsMod reducedInteger p) = Q := Subtype.ext hq.symm
    rw [hSame, show (reducedPrimeEquiv p).symm Q = P' from (reducedPrimeEquiv p).symm_apply_apply P']

/-- The nonzero prime ideal in a table row. -/
noncomputable def smallPrimeIdealNonzeroAt (i : Fin smallPrimeLabels.length) :
    (Ideal (𝓞 CubicField))⁰ :=
  ⟨(smallPrimeIdealAt i).val,
    mem_nonZeroDivisors_iff_ne_zero.mpr (smallPrimeIdealAt i).property.1.ne_zero⟩

/-- The prime ideal classes indexed by the table. -/
noncomputable def smallPrimeClassAt (i : Fin smallPrimeLabels.length) : ClassGroup (𝓞 CubicField) :=
  ClassGroup.mk0 (smallPrimeIdealNonzeroAt i)

set_option maxHeartbeats 1000000 in
/-- The 46 entries of the table generate the entire ideal class group. -/
theorem smallPrimeClassAt_generate : Subgroup.closure (Set.range smallPrimeClassAt) = ⊤ := by
  have hSet : Set.range smallPrimeClassAt = smallPrimeClasses := by
    apply le_antisymm
    · intro C hC
      obtain ⟨i, hi⟩ := hC
      exact ⟨smallPrimeIdealNonzeroAt i, (smallPrimeIdealAt i).property.1,
        (smallPrimeIdealAt i).property.2, hi⟩
    · intro C hC
      obtain ⟨I, hPI, hNI, hEq⟩ := hC
      let P : SmallPrimeIdeal := ⟨I.val, hPI, hNI⟩
      obtain ⟨i, hi⟩ := smallPrimeIdealAt_surjective P
      have hIdeal : smallPrimeIdealNonzeroAt i = I :=
        Subtype.ext (congrArg (fun Q : SmallPrimeIdeal => Q.val) hi)
      exact ⟨i, (congrArg (ClassGroup.mk0 (R := 𝓞 CubicField)) hIdeal).trans hEq⟩
  rw [hSet, smallPrimeClasses_generate]

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.small_linear_factor_iff
#print axioms LeftToSolve.BSD.Curve234446.count_small_linear_factors
#print axioms LeftToSolve.BSD.Curve234446.small_factor_higher_shape
#print axioms LeftToSolve.BSD.Curve234446.smallPrimeIdealAt_surjective
#print axioms LeftToSolve.BSD.Curve234446.smallPrimeClassAt_generate
#print axioms LeftToSolve.BSD.Curve234446.smallPrimeIdealAt_absNorm
#print axioms LeftToSolve.BSD.Curve234446.smallPrimeIdealAt_factor
#print axioms LeftToSolve.BSD.Curve234446.smallPrimeIdealAt_injective
