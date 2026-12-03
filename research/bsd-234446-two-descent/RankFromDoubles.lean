-- SPDX-License-Identifier: Apache-2.0
import Mathlib

namespace LeftToSolve.BSD

/-- Reducing the free part of a finitely generated abelian group modulo two
gives a quotient of its group of classes modulo doubles. -/
theorem pow_finrank_le_card_mod_doubles (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    [Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range)] :
    2 ^ Module.finrank ℤ G ≤ Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) := by
  classical
  let T := Submodule.torsion ℤ G
  obtain ⟨n,b⟩ : Σ n, Module.Basis (Fin n) ℤ (G ⧸ T) := Module.basisOfFiniteTypeTorsionFree'
  have hn : Module.finrank ℤ G = n := by
    rw [← finrank_quotient_eq_of_le_torsion (M' := T) le_rfl,
      Module.finrank_eq_card_basis b, Fintype.card_fin]
  let coord : G →+ (Fin n → ℤ) := b.equivFun.toAddEquiv.toAddMonoidHom.comp T.mkQ.toAddMonoidHom
  let reduction : G →+ (Fin n → ZMod 2) :=
    { toFun := fun x i => (coord x i : ZMod 2)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  have surj : Function.Surjective reduction := by
    intro y
    choose v hv using fun i => ZMod.intCast_surjective (y i)
    obtain ⟨x,hx⟩ := T.mkQ_surjective (b.equivFun.symm v)
    refine ⟨x,?_⟩
    change (fun i => ((b.equivFun (T.mkQ x) i : ℤ) : ZMod 2)) = y
    rw [hx,b.equivFun.apply_symm_apply]
    exact funext hv
  have killed : (nsmulAddMonoidHom (α := G) 2).range ≤ reduction.ker := by
    rintro _ ⟨y,rfl⟩
    change reduction (2 • y) = 0
    rw [map_nsmul]
    exact ZModModule.char_nsmul_eq_zero 2 _
  let lift := QuotientAddGroup.lift _ reduction killed
  have onto : Function.Surjective lift := by
    intro y
    obtain ⟨x,hx⟩ := surj y
    exact ⟨QuotientAddGroup.mk' _ x,hx⟩
  rw [hn]
  simpa using Nat.card_le_card_of_surjective lift onto

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.pow_finrank_le_card_mod_doubles
