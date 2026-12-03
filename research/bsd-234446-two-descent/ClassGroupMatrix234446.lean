-- SPDX-License-Identifier: Apache-2.0
import ClassGroupRationalRelations234446
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Relation matrix modulo two for the 234446.a1 descent field

The matrix records the exponents in the actual principal ideal
factorizations. Its selected 44 columns have an inverse over the
field of two elements, checked by exact arithmetic.
-/

namespace LeftToSolve.BSD.Curve234446

private def relationRows : Array ℕ :=
  #[2, 4, 24, 96, 1792,
    57344, 3670016, 29360128, 939524096, 30064771072,
    481036337152, 3848290697216, 61572651155456, 265, 16844800,
    524290, 557056, 4360, 424, 38654705792,
    139586438144, 68719477762, 549756076545, 17592186044929, 17179869184,
    8589935617, 8389120, 268976128, 134219904, 1073742849,
    1196033, 1099511627792, 2049, 4398048608273, 2114560,
    65568, 2199024304128, 274877915152, 4194368, 8796629893120,
    35201554055170, 8591048706, 100663296, 67108992]

private def pivotColumns : Array ℕ :=
  #[1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
    35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]

private def inverseRows : Array ℕ :=
  #[1, 2, 4, 1671170396432, 1671170396440,
    1671170142480, 8192, 313599737992, 313599746200, 4294967296,
    139264, 3887407141233, 3887407042896, 98305, 1705530134800,
    331853390041, 3975458109701, 32769, 4140877279625, 4140877246920,
    1946048303384, 313532629128, 1701235183888, 14865309675792, 10467263164688,
    1666606739728, 3887272857937, 2255294308673, 314136617112, 4024849241460,
    313650078360, 313633300632, 16777216, 1976197239688, 313601843353,
    4261138527724, 4024846094709, 4211744242061, 2147483652, 4209596756361,
    4149467181516, 2805050122561, 313608126600, 3041348841929]

def classRelationMatrix : Matrix (Fin 44) (Fin 46) (ZMod 2) :=
  fun i j ↦ ((relationRows[i.val]?.getD 0).testBit j.val).toNat

private def selectedColumn (j : Fin 44) : Fin 46 :=
  ⟨(pivotColumns[j.val]?.getD 0) % 46, Nat.mod_lt _ (by decide)⟩

private def pivotMatrix : Matrix (Fin 44) (Fin 44) (ZMod 2) :=
  fun i j ↦ classRelationMatrix i (selectedColumn j)

private def inverseMatrix : Matrix (Fin 44) (Fin 44) (ZMod 2) :=
  fun i j ↦ ((inverseRows[i.val]?.getD 0).testBit j.val).toNat

local instance (i j : Fin 44) : Decidable ((pivotMatrix * inverseMatrix) i j =
    (1 : Matrix (Fin 44) (Fin 44) (ZMod 2)) i j) := ZMod.decidableEq 2 _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem pivot_mul_inverse : pivotMatrix * inverseMatrix = 1 := by
  ext i j
  revert i j
  decide +kernel

/-- The actual principal-ideal relations are linearly independent modulo two. -/
theorem classRelationRows_independent :
    LinearIndependent (ZMod 2) (fun i ↦ classRelationMatrix i) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft (ZMod 2) (ZMod 2) selectedColumn)
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := pivotMatrix)
  have h := congrArg Matrix.det pivot_mul_inverse
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h


/-- The row of the relation matrix for a rational prime. -/
def rationalRelationRow (i : RationalRelationIndex) : Fin 44 :=
  ⟨i.val, by
    have h : i.val < 13 := lt_of_lt_of_eq i.isLt rationalPrimeRelations_length
    omega⟩

/-- The row of the relation matrix for an explicit non-rational element. -/
def principalRelationRow (i : Fin relationNormWitnesses.length) : Fin 44 :=
  ⟨13 + i.val, by
    have h : i.val < 31 := lt_of_lt_of_eq i.isLt relationNormWitnesses_length
    omega⟩

/-- The exponent modulo two of a given ideal in a factor list. -/
def factorExponentModTwo (factors : List (ℕ × ℕ)) (j : ℕ) : ZMod 2 :=
  ((factors.map fun f => if f.1 = j then f.2 else 0).sum : ℕ)

local instance (i : RationalRelationIndex) (j : Fin 46) : Decidable
    (classRelationMatrix (rationalRelationRow i) j =
      factorExponentModTwo (rationalPrimeRelations.get i).factorPowers j.val) :=
  ZMod.decidableEq 2 _ _

local instance (i : Fin relationNormWitnesses.length) (j : Fin 46) : Decidable
    (classRelationMatrix (principalRelationRow i) j =
      factorExponentModTwo (relationNormWitnesses.get i).factorPowers j.val) :=
  ZMod.decidableEq 2 _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem rationalRelationRow_correct : ∀ (i : RationalRelationIndex) (j : Fin 46),
    classRelationMatrix (rationalRelationRow i) j =
      factorExponentModTwo (rationalPrimeRelations.get i).factorPowers j.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem principalRelationRow_correct : ∀ (i : Fin relationNormWitnesses.length) (j : Fin 46),
    classRelationMatrix (principalRelationRow i) j =
      factorExponentModTwo (relationNormWitnesses.get i).factorPowers j.val := by
  decide +kernel

end LeftToSolve.BSD.Curve234446

#print axioms LeftToSolve.BSD.Curve234446.classRelationRows_independent
#print axioms LeftToSolve.BSD.Curve234446.rationalRelationRow_correct
#print axioms LeftToSolve.BSD.Curve234446.principalRelationRow_correct
