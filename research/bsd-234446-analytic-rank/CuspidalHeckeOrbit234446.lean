-- SPDX-License-Identifier: Apache-2.0
import CuspidalWinding234446

/-! Evaluate the two good-prime Hecke orbits at zero and infinity on
the quotient of the projective rational line by Γ₀(234446). -/

namespace LeftToSolve.BSD.Cuspidal234446

/-- The projective rational line, with infinity represented by none. -/
abbrev Endpoint := Option ℚ

private def fraction (u v : ℚ) : Endpoint := if v = 0 then none else some (u / v)

private def mobius (a b c d : ℤ) : Endpoint → Endpoint
  | none => fraction a (234446 * c)
  | some z => fraction (a * z + b) (234446 * c * z + d)

/-- Quotient by the action of the integral determinant-one matrices whose
lower-left entry is divisible by 234446. -/
private inductive LevelMove : Endpoint → Endpoint → Prop
  | act (a b c d : ℤ) (det : a*d-b*(234446*c) = 1) (z : Endpoint) :
      LevelMove z (mobius a b c d z)

def LevelCusp := Quot LevelMove
def cusp (z : Endpoint) : LevelCusp := Quot.mk _ z

theorem representative_at_zero (p i : ℕ) (hp : p = 3 ∨ p = 5) (hi : i < p) :
    cusp (some ((i : ℚ) / p)) = cusp (some 0) := by
  have hp0 : (p : ℚ) ≠ 0 := by rcases hp with rfl | rfl <;> norm_num
  by_cases iz : i = 0
  · simp [iz]
  obtain ⟨a,c,h⟩ := cusp_representatives p i hp (Nat.pos_of_ne_zero iz) hi
  have hdet : a * (p : ℤ) - (i : ℤ) * (234446*c) = 1 := by
    simpa [Matrix.det_fin_two] using h
  have he : cusp (some 0) = cusp (mobius a (i : ℤ) c (p : ℤ) (some 0)) :=
    Quot.sound (LevelMove.act a (i : ℤ) c (p : ℤ) hdet (some 0))
  simpa [mobius, fraction, hp0] using he.symm

/-- Sum over the standard good-prime coset representatives on a chosen point
of the projective rational line. The map on cusps may take values in any
abelian group. -/
def heckeSum {A : Type*} [AddCommGroup A] (j : LevelCusp → A) (p : ℕ) (z : Endpoint) : A :=
  j (cusp (z.map (fun x => (p : ℚ) * x))) +
    ∑ i ∈ Finset.range p, j (cusp (z.map (fun x => (x + (i : ℚ)) / p)))

def cuspDifference {A : Type*} [AddCommGroup A] (j : LevelCusp → A) : A :=
  j (cusp (some 0)) - j (cusp none)

theorem hecke_cusp_difference {A : Type*} [AddCommGroup A]
    (j : LevelCusp → A) (p : ℕ) (hp : p = 3 ∨ p = 5) :
    heckeSum j p (some 0) - heckeSum j p none = (p+1) • cuspDifference j := by
  have hz : (∑ i ∈ Finset.range p, j (cusp (some ((i : ℚ) / p)))) =
      p • j (cusp (some 0)) := by
    calc
      _ = ∑ _i ∈ Finset.range p, j (cusp (some 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [representative_at_zero p i hp (Finset.mem_range.mp hi)]
      _ = _ := by simp
  simp only [heckeSum, Option.map_some, mul_zero, zero_add, Option.map_none]
  rw [hz]
  simp [cuspDifference, add_nsmul, nsmul_sub]
  abel

private theorem scalar_id {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) :
    (n • AddMonoidHom.id A) a = (n : ℤ) • a := by
  simp [natCast_zsmul]

/-- Only the two projected newform eigenvalue identities are required.
The source-side Hecke action at the two cusps is computed in the quotient. -/
theorem projected_cusp_zero {A : Type*} [AddCommGroup A] (j : LevelCusp → A)
    (h₃ : heckeSum j 3 (some 0) - heckeSum j 3 none = (-3 : ℤ) • cuspDifference j)
    (h₅ : heckeSum j 5 (some 0) - heckeSum j 5 none = (-4 : ℤ) • cuspDifference j) :
    cuspDifference j = 0 := by
  rw [hecke_cusp_difference j 3 (Or.inl rfl)] at h₃
  rw [hecke_cusp_difference j 5 (Or.inr rfl)] at h₅
  let T₃ : A →+ A := 4 • AddMonoidHom.id A
  let T₅ : A →+ A := 6 • AddMonoidHom.id A
  apply cusp_image_zero T₃ T₅ (AddMonoidHom.id A) (cuspDifference j)
  · exact scalar_id 4 _
  · exact scalar_id 6 _
  · exact h₃
  · exact h₅

/-- Central vanishing and the weak-BSD criterion using the computed cusp orbits
and the projected newform eigenvalues. Modular uniformization, its comparison
with the period lattice, the path integral, and the Fricke identity are inputs. -/
theorem central_from_projected_eigenvalues (h : FourierFricke234446)
    {A : Type*} [AddCommGroup A] (j : LevelCusp → A) (uniformize : ℝ →+ A)
    (h₃ : heckeSum j 3 (some 0) - heckeSum j 3 none = (-3 : ℤ) • cuspDifference j)
    (h₅ : heckeSum j 5 (some 0) - heckeSum j 5 none = (-4 : ℤ) • cuspDifference j)
    (hk : uniformize.ker = AddSubgroup.zmultiples Period234446.realAGMPeriod)
    (path : uniformize Winding234446.winding = cuspDifference j) :
    fourierContinuation234446 h 1 = 0 ∧
      (WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
        iteratedDeriv 2 (fourierContinuation234446 h) 1 = 0) := by
  rw [hecke_cusp_difference j 3 (Or.inl rfl)] at h₃
  rw [hecke_cusp_difference j 5 (Or.inr rfl)] at h₅
  exact central_and_rank_criterion h (4 • AddMonoidHom.id A) (6 • AddMonoidHom.id A)
    (AddMonoidHom.id A) (cuspDifference j) uniformize (scalar_id 4 _) (scalar_id 6 _) h₃ h₅ hk path

end LeftToSolve.BSD.Cuspidal234446

#print axioms LeftToSolve.BSD.Cuspidal234446.representative_at_zero
#print axioms LeftToSolve.BSD.Cuspidal234446.hecke_cusp_difference
#print axioms LeftToSolve.BSD.Cuspidal234446.projected_cusp_zero

#print axioms LeftToSolve.BSD.Cuspidal234446.central_from_projected_eigenvalues
