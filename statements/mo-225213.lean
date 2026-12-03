import Mathlib

/-!
# A good prime at which rational-function-field rank drops

MathOverflow 225213 asks whether the rank after reduction at a good prime
bounds the Mordell–Weil rank over Q(t). As posed, the curve may be constant.
For the constant curve obtained from 234446.a1 the rank comparison can fail:
four independent sections exist over Q(t), but at the good prime seven the
whole group over F₇(t) has thirteen points. The statement concerns the
ordinary algebraic rank, with constant sections included.

Source: https://mathoverflow.net/questions/225213
Curve: https://www.lmfdb.org/EllipticCurve/Q/234446/a/1
Formal statement and certificate: @manolosake
-/

namespace OMA.S_mo_225213

noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def model : WeierstrassCurve ℤ := ⟨0,0,0,-1267,17230⟩
def genericFiber : WeierstrassCurve ℚ := model.map (Int.castRingHom ℚ)
def reducedFiber : WeierstrassCurve (ZMod 7) := model.map (Int.castRingHom (ZMod 7))

open Classical in
theorem main :
    ((model.Δ : ℤ) : ZMod 7) ≠ 0 ∧
    (∃ v : Fin 4 → (genericFiber.baseChange (RatFunc ℚ)).toAffine.Point,
      LinearIndependent ℤ v) ∧
    Nat.card (reducedFiber.baseChange (RatFunc (ZMod 7))).toAffine.Point = 13 ∧
    ∀ R : (reducedFiber.baseChange (RatFunc (ZMod 7))).toAffine.Point, (13:ℕ) • R = 0 := by
  sorry

end
end OMA.S_mo_225213
