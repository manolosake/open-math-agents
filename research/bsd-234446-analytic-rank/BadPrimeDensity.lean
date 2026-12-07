import Mathlib

namespace RankFourLocal

def model (R : Type) [CommRing R] : WeierstrassCurve.Affine R :=
  ⟨1,-1,0,-79,289⟩

def p : ℕ := 117223
def n : ℤ := 55049122543752454761016645302175436383572158340
def m : ℤ := -2034646962564525617308534242805877409313253449751385783722627735418973
def d : ℤ := 97546912141776339239971

/-- The integral projective coordinates give x=n/d², y=m/d³.
The formal parameter divided by p reduces to 92083. -/
theorem odd_witness :
    m^2 + n*m*d = n^3 - n^2*d^2 - 79*n*d^4 + 289*d^6 ∧
    d = (p:ℤ)*832148231505560677 ∧
    n % (p:ℤ) = 9252 ∧ m % (p:ℤ) = 1548 ∧
    (-n*832148231505560677 - 92083*m) % (p:ℤ) = 0 := by
  norm_num [n,m,d,p]

theorem discriminant :
    (model ℤ).Δ = 4*(p:ℤ) ∧ (model ℤ).c₄ = 3801 ∧ Nat.Prime p :=
  ⟨by norm_num [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, p],
   by norm_num [model, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄],
   by norm_num [p]⟩

/-- The split node is at x=7592 in the coordinates Y=2y+x.
The torus coordinate of (-10,7) is the displayed primitive element. -/
theorem split_node :
    (∀ x : ZMod 117223, 4*x^3-3*x^2-316*x+1156 = 4*(x+44489)*(x-7592)^2) ∧
    (84048 : ZMod 117223)^2 = 12*7592-3 ∧
    (4 + 84048*((-10 : ZMod 117223)-7592)) = 49681 ∧
    (4 - 84048*((-10 : ZMod 117223)-7592)) = 97815*49681 ∧
    (model ℚ).Equation (-10) 7 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  · intro x
    ring_nf
    reduce_mod_char
    have hc : (117222 : ZMod 117223)*3=117220 := by decide +kernel
    linear_combination (x^2) * hc
  · norm_num [model, WeierstrassCurve.Affine.equation_iff]

theorem torus_order_cert :
    117222 = 2*3*7*2791 ∧ Nat.Prime 2791 ∧
    (97815 : ZMod 117223)^117222 = 1 ∧
    (97815 : ZMod 117223)^58611 = 117222 ∧
    (97815 : ZMod 117223)^39074 = 76832 ∧
    (97815 : ZMod 117223)^16746 = 38686 ∧
    (97815 : ZMod 117223)^42 = 57348 := by
  refine ⟨rfl, by norm_num1, ?_, ?_, ?_, ?_, ?_⟩ <;> reduce_mod_char

/-- A representative of the nonidentity component, a nontrivial smooth
residue point, and generators on both sides of the 2-adic logarithm radius. -/
theorem two_witnesses :
    (model ℚ).Equation 0 17 ∧ (model ℚ).Equation 5 (-2) ∧
    (model ℚ).Equation (-9/4) (179/8) ∧ (model ℚ).Equation (-107/16) (1623/64) ∧
    -((-9/4 : ℚ)/(179/8)) = 18/179 ∧ -((-107/16 : ℚ)/(1623/64)) = 428/1623 ∧
    ¬ (model (ZMod 2)).Nonsingular 0 1 ∧ (model (ZMod 2)).Nonsingular 1 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [model, WeierstrassCurve.Affine.nonsingular_iff,
    WeierstrassCurve.Affine.equation_iff] <;> decide +kernel

end RankFourLocal

#print axioms RankFourLocal.odd_witness
#print axioms RankFourLocal.discriminant
#print axioms RankFourLocal.split_node
#print axioms RankFourLocal.torus_order_cert
#print axioms RankFourLocal.two_witnesses
