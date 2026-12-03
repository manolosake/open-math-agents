-- SPDX-License-Identifier: Apache-2.0
import ArithmeticAnalytic234446
import CentralWindingMellin234446

/-! The half-period relation gives the central zero needed by the
rank-four BSD criterion for 234446.a1. -/

namespace LeftToSolve.BSD

/-- A half-period lattice relation with period at least 1/100 supplies the
central zero in the rank-four criterion. The only central derivative left
in the conclusion is the ordinary second derivative. -/
theorem weakBSD234446_iff_second_derivative_of_winding_lattice
    (h : FourierFricke234446) {period : ℝ} (hp : (1:ℝ)/100 ≤ period)
    (hlattice : ∃ z : ℤ, 2 * Winding234446.winding = (z:ℝ) * period) :
    WeierstrassCurve.Affine.NumberField.WeakBSD model234446Rat.toAffine ↔
      iteratedDeriv 2 (fourierContinuation234446 h) 1 = 0 :=
  weakBSD234446_iff_second_derivative h
    (Winding234446.central_value_zero_of_half_period h hp hlattice)

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.weakBSD234446_iff_second_derivative_of_winding_lattice
