-- SPDX-License-Identifier: Apache-2.0
import ClassGroupPrimeMembership234446

/-!
# Finite polynomial certificates for the class group computation

The executable part uses lists of integral coefficients ordered from
constant to leading term. These operations have the usual interpretation
as polynomials after mapping into any commutative coefficient ring.
-/

namespace LeftToSolve.BSD.Curve234446.RelationPolynomial

open Polynomial

def add (as bs : List ℤ) : List ℤ :=
  match as with
  | [] => bs
  | a :: as => match bs with
    | [] => a :: as
    | b :: bs => (a + b) :: add as bs
termination_by structural as

def scale (a : ℤ) (bs : List ℤ) : List ℤ := bs.map (a * ·)

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => add (scale a bs) (0 :: mul as bs)

def pow (as : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mul (pow as n) as

def congruent (p : ℕ) (as bs : List ℤ) : Bool :=
  match as with
  | [] => bs.all fun b => b % (p : ℤ) == 0
  | a :: as => match bs with
    | [] => (a % (p : ℤ) == 0) && congruent p as []
    | b :: bs => (a % (p : ℤ) == b % (p : ℤ)) && congruent p as bs
termination_by structural as

/-- Interpret a finite coefficient list as a polynomial over R. -/
noncomputable def asPolynomial (R : Type*) [CommRing R] : List ℤ → R[X]
  | [] => 0
  | a :: as => C (a : R) + X * asPolynomial R as

variable (R : Type*) [CommRing R]

@[simp] theorem asPolynomial_add (as bs : List ℤ) :
    asPolynomial R (add as bs) = asPolynomial R as + asPolynomial R bs := by
  induction as generalizing bs with
  | nil => simp [add, asPolynomial]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, asPolynomial]
    | cons b bs =>
      simp only [add, asPolynomial, ih, Int.cast_add, map_add, mul_add]
      abel

@[simp] theorem asPolynomial_scale (a : ℤ) (bs : List ℤ) :
    asPolynomial R (scale a bs) = C (a : R) * asPolynomial R bs := by
  induction bs with
  | nil => simp [scale, asPolynomial]
  | cons b bs ih =>
    change C ((a * b : ℤ) : R) + X * asPolynomial R (scale a bs) =
      C (a : R) * (C (b : R) + X * asPolynomial R bs)
    rw [ih, Int.cast_mul, map_mul]
    ring

@[simp] theorem asPolynomial_mul (as bs : List ℤ) :
    asPolynomial R (mul as bs) = asPolynomial R as * asPolynomial R bs := by
  induction as with
  | nil => simp [mul, asPolynomial]
  | cons a as ih =>
    simp only [mul, asPolynomial_add, asPolynomial_scale, asPolynomial, Int.cast_zero,
      map_zero, zero_add, ih, add_mul, mul_assoc]

@[simp] theorem asPolynomial_pow (as : List ℤ) (n : ℕ) :
    asPolynomial R (pow as n) = asPolynomial R as ^ n := by
  induction n with
  | zero => simp [pow, asPolynomial]
  | succ n ih => rw [pow, asPolynomial_mul, ih, pow_succ]

theorem asPolynomial_map (S : Type*) [CommRing S] (f : R →+* S) (as : List ℤ) :
    (asPolynomial R as).map f = asPolynomial S as := by
  induction as with
  | nil => simp [asPolynomial]
  | cons a as ih => simp [asPolynomial, ih]

/-- Arithmetic congruence of lists implies equality in the polynomial ring modulo p. -/
theorem eq_of_congruent (p : ℕ) (as bs : List ℤ) (h : congruent p as bs = true) :
    asPolynomial (ZMod p) as = asPolynomial (ZMod p) bs := by
  have hCastZero (a : ℤ) (ha : a % (p : ℤ) = 0) : (a : ZMod p) = 0 := by
    rw [← ZMod.intCast_mod a p, ha, Int.cast_zero]
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [congruent, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      have hTail := ih h.2
      simp only [asPolynomial, hCastZero b h.1, map_zero, zero_add] at hTail ⊢
      rw [← hTail, mul_zero]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [congruent, Bool.and_eq_true, beq_iff_eq] at h
      change C (a : ZMod p) + X * asPolynomial (ZMod p) as = 0
      have hTail : asPolynomial (ZMod p) as = 0 := ih [] h.2
      rw [hCastZero a h.1, hTail, map_zero, mul_zero, add_zero]
    | cons b bs =>
      simp only [congruent, Bool.and_eq_true, beq_iff_eq] at h
      rw [asPolynomial, asPolynomial, (ZMod.intCast_eq_intCast_iff' a b p).mpr h.1, ih bs h.2]

end LeftToSolve.BSD.Curve234446.RelationPolynomial

#print axioms LeftToSolve.BSD.Curve234446.RelationPolynomial.eq_of_congruent
#print axioms LeftToSolve.BSD.Curve234446.RelationPolynomial.asPolynomial_mul
