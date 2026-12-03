import Mathlib

/-!
# Nonsquare discriminants of rational elliptic curves

For the short integral model y² = x³ + Ax + B use the usual naive height
max(|A|³, B²). At every integer height H the bounds on |A| and |B| are
the integer parts of the cube root and the square root of H. Each rational isomorphism class has a unique such integral
short model after removing every common scaling (A,B) ↦ (p⁴A,p⁶B).
Singular cubics are excluded. The discriminant is −16(4A³ + 27B²).
The question asks for the density of nonsquares, in this ordering.

Source: https://mathoverflow.net/questions/218745
-/

namespace OMA.S_mo_218745

def discriminant (A B : ℤ) : ℤ := -16*(4*A^3+27*B^2)

def primitiveModel (v : ℤ × ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ((p:ℤ)^4 ∣ v.1 ∧ (p:ℤ)^6 ∣ v.2)

noncomputable def heightModels (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  let A : ℤ := Nat.nthRoot 3 H
  let B : ℤ := Nat.nthRoot 2 H
  exact ((Finset.Icc (-A) A) ×ˢ (Finset.Icc (-B) B)).filter
    (fun v => discriminant v.1 v.2 ≠ 0 ∧ primitiveModel v)

noncomputable def nonsquareModels (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (heightModels H).filter (fun v => ¬ IsSquare (discriminant v.1 v.2))

open Filter Topology

theorem main :
    Tendsto (fun n : ℕ => ((nonsquareModels n).card : ℝ) / (heightModels n).card)
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_218745
