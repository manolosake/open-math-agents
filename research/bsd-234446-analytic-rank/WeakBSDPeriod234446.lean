-- SPDX-License-Identifier: Apache-2.0
import WeakBSDWinding234446
import RealPeriodAGM234446
import FormalConjecturesForMathlib.AlgebraicGeometry.EllipticCurve.GlobalPeriod

/-! The completed-square cubic and the period in the winding condition for 234446.a1. -/

namespace LeftToSolve.BSD

/-- The canonical two-division polynomial used in the real period integrand
of the minimal model is exactly the cubic whose three roots were isolated. -/
theorem model234446_real_radicand (x : ℝ) :
    ((model234446Rat.map (Rat.castHom ℝ)).Ψ₂Sq).eval x = Period234446.cubic x := by
  simp [model234446Rat,model234446Int,WeierstrassCurve.Ψ₂Sq,WeierstrassCurve.b₂,
    WeierstrassCurve.b₄,WeierstrassCurve.b₆,Period234446.cubic]
  ring

/-- The checked size of the period eliminates the separate lower-bound
hypothesis. The integral lattice relation and the real Fricke identity
remain the arithmetic and modular inputs. -/
theorem weakBSD234446_iff_second_derivative_of_agm_lattice (h : FourierFricke234446)
    (hlattice : ∃ z : ℤ, 2 * Winding234446.winding = (z:ℝ) * Period234446.realAGMPeriod) :
    WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
      iteratedDeriv 2 (fourierContinuation234446 h) 1 = 0 :=
  weakBSD234446_iff_second_derivative_of_winding_lattice h
    (by linarith only [Period234446.one_lt_realAGMPeriod]) hlattice

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.model234446_real_radicand
#print axioms LeftToSolve.BSD.weakBSD234446_iff_second_derivative_of_agm_lattice
