import OMAStatements.S_mo_225213

/-!
The characteristic-zero lower bound is certified by fifteen local obstructions
to halving, then extended to Q(t) by the injective constant-field homomorphism.
Over F₇(t), the equation is y² = x³ + 3. Coprimality of a reduced numerator
and denominator produces a primitive polynomial Fermat–Catalan equation of
signature (3,6,2). Its solutions are constant. Counting the remaining points
on the finite-field curve gives thirteen.
-/

noncomputable section
open scoped Classical
namespace RankCertificate234446

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

def W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-1267,17230⟩

private instance : W.IsElliptic := by
  rw [W.isElliptic_iff, isUnit_iff_ne_zero]
  norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private def xy : W.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => some (x,y)

private theorem tangent_root (Q : W.Point) {u v : ℚ}
    (double : xy ((2 : ℕ) • Q) = some (u,v)) :
    ∃ m : ℚ, m^4 - 6*u*m^2 - 8*v*m - 3*u^2 + 5068 = 0 := by
  cases Q with
  | zero =>
    change xy ((2 : ℕ) • (0 : W.Point)) = some (u,v) at double
    rw [nsmul_zero] at double
    contradiction
  | some x y ns =>
    by_cases hy : y = W.negY x y
    · rw [two_nsmul, Point.add_self_of_Y_eq hy] at double
      contradiction
    · let m := W.slope x x y y
      have hm : m*(2*y) = 3*x^2-1267 := by
        have yn : y ≠ 0 := by intro z; apply hy; simp [z, W, negY]
        dsimp [m]
        rw [slope_of_Y_ne rfl hy]
        simp [W]
        field_simp
        ring
      rw [two_nsmul, Point.add_self_of_Y_ne hy] at double
      change some (W.addX x x m,W.addY x x y m) = some (u,v) at double
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj double)
      refine ⟨m,?_⟩
      simp only [addY,negY,negAddY,addX,W,zero_mul,add_zero,sub_zero]
      linear_combination 4*hm

private noncomputable def quarticPoly (a b c : ℤ) : ℤ[X] := X^4+(C a*X^2+C b*X+C c)

private theorem integral_quartic {a b c : ℤ} {w : ℚ}
    (zero : w^4 + (a:ℚ)*w^2 + (b:ℚ)*w + c = 0) :
    ∃ n : ℤ, n^4+a*n^2+b*n+c = 0 := by
  have monic : (quarticPoly a b c).Monic := by unfold quarticPoly; monicity!
  have eval : (Polynomial.aeval w) (quarticPoly a b c) = 0 := by
    simpa [quarticPoly, add_assoc] using zero
  obtain ⟨n,hn,_⟩ := exists_integer_of_is_root_of_monic monic eval
  refine ⟨n,?_⟩
  change w = (n : ℚ) at hn
  rw [hn] at zero
  exact_mod_cast zero

private theorem no_half (X Y D : ℤ) (hD : D ≠ 0) (p : ℕ)
    (noRoot : ∀ r : ZMod p, r^4 - 6*X*r^2 - 8*Y*r - 3*(X:ZMod p)^2 + 5068*(D:ZMod p)^4 ≠ 0)
    (P : W.Point) (coordinates : xy P = some ((X:ℚ)/D^2,(Y:ℚ)/D^3)) :
    ¬ ∃ Q, (2 : ℕ) • Q = P := by
  rintro ⟨Q,eqn⟩
  obtain ⟨m,hm⟩ := tangent_root Q (eqn ▸ coordinates)
  have nz : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have h := integral_quartic (a := -6*X) (b := -8*Y)
    (c := -3*X^2+5068*D^4) (w := (D:ℚ)*m) (by
      push_cast
      field_simp [nz] at hm
      linear_combination hm)
  obtain ⟨n,hn⟩ := h
  apply noRoot (n:ZMod p)
  have integral : n^4 - 6*X*n^2 - 8*Y*n - 3*X^2 + 5068*D^4 = 0 := by linear_combination hn
  have reduced := congrArg (fun z : ℤ => (z : ZMod p)) integral
  simpa using reduced

private def point (x y : ℚ) (eqn : y^2 = x^3-1267*x+17230) : W.Point :=
  Point.mk (x := x) (y := y) ((W.equation_iff x y).mpr (by
    simpa [W, sub_eq_add_neg] using eqn))

def generator₀ := point 23 16 (by norm_num)
def generator₁ := point 15 40 (by norm_num)
def generator₂ := point 19 4 (by norm_num)
def generator₃ := point 31 88 (by norm_num)

private def select (bit : Bool) (P : W.Point) : W.Point := if bit then P else 0

private def subset (a b c d : Bool) : W.Point :=
  select a generator₀ + select b generator₁ + select c generator₂ + select d generator₃


/- Local obstructions for the fifteen nonempty subsets of the four points. -/
set_option maxRecDepth 5000 in
private theorem subset_not_double (a b c d : Bool)
    (nonempty : a = true ∨ b = true ∨ c = true ∨ d = true) :
    ¬ ∃ Q, (2 : ℕ) • Q = subset a b c d := by
  cases a <;> cases b <;> cases c <;> cases d
  · simp at nonempty
  · exact no_half 31 88 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 19 4 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-1) 136 1 (by decide) 13 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 15 40 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-37) 116 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 47 248 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 22 2 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 23 16 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 27 (-52) 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-33) 152 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 3 (-116) 1 (by decide) 5 (by decide +kernel) _ (by decide +kernel)
  · exact no_half (-29) (-172) 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 151 (-712) 3 (by decide) 17 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 211 (-548) 3 (by decide) 13 (by decide +kernel) _ (by decide +kernel)
  · exact no_half 151 (-1808) 1 (by decide) 11 (by decide +kernel) _ (by decide +kernel)

private theorem no_cubic_root (x : ℚ) : x^3-1267*x+17230 ≠ 0 := by
  intro zero
  let f : ℤ[X] := X^3+(C (-1267)*X+C 17230)
  have mf : f.Monic := by dsimp [f]; monicity!
  have ev : aeval x f = 0 := by
    change f.eval₂ (Int.castRingHom ℚ) x = 0
    simp only [f, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat]
    linear_combination zero
  obtain ⟨n, hn, _⟩ := exists_integer_of_is_root_of_monic mf ev
  change x = (n : ℚ) at hn
  rw [hn] at zero
  have integral : n^3-1267*n+17230 = 0 := by exact_mod_cast zero
  have reduced := congrArg (fun z : ℤ => (z : ZMod 3)) integral
  have test : ∀ r : ZMod 3, r^3-1267*r+17230 ≠ 0 := by decide +kernel
  exact test n (by simpa using reduced)

private theorem two_torsion_free {Q : W.Point} (zero : (2 : ℕ) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    by_cases hy : y = W.negY x y
    · have yn : y = 0 := by
        simp only [W, negY, zero_mul, sub_zero] at hy
        linarith
      have eqn := (W.equation_iff x y).mp h.1
      rw [yn] at eqn
      simp only [W, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] at eqn
      exact (no_cubic_root x (by linarith)).elim
    · rw [two_nsmul, Point.add_self_of_Y_ne hy] at zero
      contradiction

private def combination (a b c d : ℤ) : W.Point :=
  a • generator₀ + b • generator₁ + c • generator₂ + d • generator₃

private def oddBit (a : ℤ) : Bool := decide (a % 2 = 1)

private theorem split_coefficient (a : ℤ) (P : W.Point) :
    a • P = (2 : ℤ) • ((a / 2) • P) + select (oddBit a) P := by
  calc
    a • P = (2*(a/2) + a%2) • P := congrArg (fun n : ℤ => n • P) (by omega)
    _ = _ := by
      rw [add_zsmul, mul_zsmul]
      by_cases h : a%2 = 1
      · simp [select, oddBit, h]
      · have hz : a%2 = 0 := by omega
        simp [select, oddBit, hz]

private theorem splitting (a b c d : ℤ) :
    combination a b c d = (2 : ℤ) • combination (a/2) (b/2) (c/2) (d/2) +
      subset (oddBit a) (oddBit b) (oddBit c) (oddBit d) := by
  unfold combination subset
  conv_lhs =>
    rw [split_coefficient a generator₀, split_coefficient b generator₁,
      split_coefficient c generator₂, split_coefficient d generator₃]
  simp only [two_zsmul]
  abel

private theorem divide_relation (a b c d : ℤ) (rel : combination a b c d = 0) :
    a%2 = 0 ∧ b%2 = 0 ∧ c%2 = 0 ∧ d%2 = 0 ∧
    combination (a/2) (b/2) (c/2) (d/2) = 0 := by
  let Q := combination (a/2) (b/2) (c/2) (d/2)
  let S := subset (oddBit a) (oddBit b) (oddBit c) (oddBit d)
  have zero : (2 : ℤ) • Q + S = 0 := (splitting a b c d).symm.trans rel
  have hS : S = -((2 : ℤ) • Q) := by
    calc
      S = -((2 : ℤ) • Q) + ((2 : ℤ) • Q + S) := by abel
      _ = _ := by rw [zero, add_zero]
  have isdouble : ∃ R : W.Point, (2 : ℕ) • R = S := by
    refine ⟨-Q, ?_⟩
    rw [hS, two_nsmul, two_zsmul]
    abel
  have none : ¬ (oddBit a = true ∨ oddBit b = true ∨ oddBit c = true ∨ oddBit d = true) :=
    fun h => subset_not_double _ _ _ _ h isdouble
  simp only [oddBit, decide_eq_true_eq] at none
  have even : a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0 := by omega
  obtain ⟨ha,hb,hc,hd⟩ := even
  refine ⟨ha,hb,hc,hd,two_torsion_free ?_⟩
  rw [two_nsmul]
  simpa [Q, S, subset, oddBit, select, ha, hb, hc, hd, two_zsmul] using zero

private theorem smaller_relation (a b c d : ℤ)
    (ha : a%2=0) (hb : b%2=0) (hc : c%2=0) (hd : d%2=0)
    (nonzero : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    (a/2).natAbs+(b/2).natAbs+(c/2).natAbs+(d/2).natAbs <
      a.natAbs+b.natAbs+c.natAbs+d.natAbs := by
  have absHalf (n : ℤ) (even : n%2=0) : n.natAbs = 2*(n/2).natAbs := by
    calc
      n.natAbs = (2*(n/2)).natAbs := congrArg Int.natAbs (by omega)
      _ = _ := by rw [Int.natAbs_mul]; rfl
  have pos : 0 < a.natAbs+b.natAbs+c.natAbs+d.natAbs := by
    by_contra! h
    have az : a.natAbs=0 := by omega
    have bz : b.natAbs=0 := by omega
    have cz : c.natAbs=0 := by omega
    have dz : d.natAbs=0 := by omega
    exact nonzero ⟨by simpa using az,by simpa using bz,by simpa using cz,by simpa using dz⟩
  have ha' := absHalf a ha
  have hb' := absHalf b hb
  have hc' := absHalf c hc
  have hd' := absHalf d hd
  omega

private theorem relation_trivial (a b c d : ℤ) (rel : combination a b c d = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  by_cases done : a=0 ∧ b=0 ∧ c=0 ∧ d=0
  · exact done
  · obtain ⟨ha,hb,hc,hd,half⟩ := divide_relation a b c d rel
    have smaller := smaller_relation a b c d ha hb hc hd done
    obtain ⟨A,B,C,D⟩ := relation_trivial (a/2) (b/2) (c/2) (d/2) half
    omega
termination_by a.natAbs+b.natAbs+c.natAbs+d.natAbs
decreasing_by assumption

/-- The four displayed points are linearly independent over the integers. -/
theorem independent : LinearIndependent ℤ ![generator₀,generator₁,generator₂,generator₃] := by
  rw [Fintype.linearIndependent_iff]
  intro f h i
  have rel : combination (f 0) (f 1) (f 2) (f 3) = 0 := by
    simpa [Fin.sum_univ_succ, combination, add_assoc] using h
  obtain ⟨h0,h1,h2,h3⟩ := relation_trivial _ _ _ _ rel
  fin_cases i <;> assumption


theorem function_field_independent : ∃ g : Fin 4 → (W.baseChange (RatFunc ℚ)).toAffine.Point,
    LinearIndependent ℤ g := by
  let φ : ℚ →ₐ[ℚ] RatFunc ℚ := Algebra.ofId ℚ (RatFunc ℚ)
  let f : W.Point →+ (W.baseChange (RatFunc ℚ)).toAffine.Point := Point.map (W' := W) φ
  let P : Fin 4 → W.Point := ![generator₀,generator₁,generator₂,generator₃]
  have inj : Function.Injective f := Point.map_injective φ
  refine ⟨fun i => f (P i), Fintype.linearIndependent_iff.mpr ?_⟩
  intro a rel j
  have zero : ∑ i, a i • P i = 0 := inj (by simpa only [map_sum, map_zsmul, map_zero] using rel)
  exact Fintype.linearIndependent_iff.mp independent a zero j

end RankCertificate234446

open Polynomial
noncomputable section
namespace ConstantMordell

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev k := ZMod 7
abbrev F := RatFunc k
private abbrev ι := algebraMap k[X] F

private theorem poly_of_pow {z : F} {n : ℕ} (hn : 0 < n) {A : k[X]}
    (h : z^n = ι A) : ∃ B : k[X], ι B = z := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  apply IsIntegral.of_pow hn
  rw [h]
  exact isIntegral_algebraMap

private theorem constant_of_pow {z : F} {n : ℕ} (hn : 0 < n) {a : k}
    (h : z^n = RatFunc.C a) : ∃ b : k, RatFunc.C b = z := by
  obtain ⟨B,hB⟩ := poly_of_pow hn (A := C a) (by simpa [ι] using h)
  have eqn : B^n = C a := (RatFunc.algebraMap_injective k) (by
    change ι (B^n) = ι (C a)
    rw [map_pow,hB,h,RatFunc.algebraMap_C])
  have degree := congrArg natDegree eqn
  simp only [natDegree_pow,natDegree_C] at degree
  have deg0 : B.natDegree=0 := by rcases Nat.mul_eq_zero.mp degree with h | h <;> omega
  obtain ⟨b,hb⟩ := Polynomial.natDegree_eq_zero.mp deg0
  exact ⟨b, by rw [← RatFunc.algebraMap_C,hb]; exact hB⟩

private theorem square_factor {D G B : k[X]} (cp : IsCoprime D G) (eqn : D*G=B^2) :
    ∃ (S : k[X]) (u : k), u ≠ 0 ∧ D = C u * S^2 := by
  obtain ⟨S,v,hv⟩ := exists_associated_pow_of_mul_eq_pow' cp eqn
  obtain ⟨u,hu,hC⟩ := Polynomial.isUnit_iff.mp v.isUnit
  refine ⟨S,u,hu.ne_zero,?_⟩
  rw [hC,mul_comm]
  exact hv.symm

/-- All rational-function points of the good reduction at seven have constant coordinates. -/
theorem constant_coordinates (x y : F) (eqn : y^2=x^3+3) :
    (∃ a : k, RatFunc.C a = x) ∧ (∃ b : k, RatFunc.C b = y) := by
  have c3 : RatFunc.C (3:k) = (3:F) := map_ofNat _ _
  by_cases hx : x=0
  · subst x
    refine ⟨⟨0,map_zero _⟩,constant_of_pow (n := 2) (a := 3) (by decide) ?_⟩
    rw [c3]
    simpa using eqn
  by_cases hy : y=0
  · subst y
    refine ⟨constant_of_pow (n := 3) (a := -3) (by decide) ?_,⟨0,map_zero _⟩⟩
    simp only [zero_pow (by decide : 2 ≠ 0)] at eqn
    rw [map_neg,c3]
    linear_combination -eqn
  let A := x.num
  let D := x.denom
  let G : k[X] := A^3+3*D^3
  have Dnz : D ≠ 0 := RatFunc.denom_ne_zero _
  have dnz : ι D ≠ 0 := RatFunc.algebraMap_ne_zero Dnz
  have aeq : ι A = x * ι D := (div_eq_iff dnz).mp (RatFunc.num_div_denom x)
  have Anz : A ≠ 0 := by intro hz; rw [hz,map_zero] at aeq; exact mul_ne_zero hx dnz aeq.symm
  have square : (y*(ι D)^2)^2 = ι (D*G) := by
    simp only [G,map_add,map_mul,map_pow,map_ofNat,aeq]
    linear_combination (ι D)^4 * eqn
  obtain ⟨B,hB⟩ := poly_of_pow (by decide : 0 < 2) square
  have dg : D*G = B^2 := (RatFunc.algebraMap_injective k) (by
    change ι (D*G) = ι (B^2)
    rw [map_pow,hB,square])
  have gnz : G ≠ 0 := by
    intro zero
    rw [zero,mul_zero,map_zero] at square
    exact pow_ne_zero _ (mul_ne_zero hy (pow_ne_zero _ dnz)) square
  have cp : IsCoprime A D := RatFunc.isCoprime_num_denom x
  have dgcp : IsCoprime D G := by
    rw [show G = A^3+(3*D^2)*D by dsimp [G]; ring]
    exact (cp.symm.pow_right (n := 3)).add_mul_right_right (3*D^2)
  obtain ⟨S,u,unz,hs⟩ := square_factor dgcp dg
  obtain ⟨T,v,vnz,ht⟩ := square_factor dgcp.symm (by simpa [mul_comm] using dg)
  have snz : S ≠ 0 := by rintro rfl; simp at hs; exact Dnz hs
  have tnz : T ≠ 0 := by rintro rfl; simp at ht; exact gnz ht
  have cop : IsCoprime A S := cp.of_isCoprime_of_dvd_right (by
    rw [hs]
    exact ⟨C u*S, by ring⟩)
  have catalan : C (1:k)*A^3 + C (3*u^3)*S^6 + C (-v)*T^2 = 0 := by
    change A^3+3*D^3=C v*T^2 at ht
    rw [hs] at ht
    simp only [map_one,map_mul,map_pow,map_ofNat,map_neg,one_mul]
    linear_combination ht
  obtain ⟨da,ds,_⟩ := Polynomial.flt_catalan (p := 3) (q := 6) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    Anz snz tnz cop one_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ unz))
    (neg_ne_zero.mpr vnz) catalan
  obtain ⟨a,ha⟩ := Polynomial.natDegree_eq_zero.mp da
  obtain ⟨w,hw⟩ := Polynomial.natDegree_eq_zero.mp ds
  have hD : D = C (u*w^2) := by rw [hs, ← hw, map_mul, map_pow]
  have Xconst : RatFunc.C (a/(u*w^2)) = x := by
    rw [← RatFunc.num_div_denom x]
    change RatFunc.C (a/(u*w^2)) = ι A / ι D
    rw [← ha,hD,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_div₀]
  refine ⟨⟨_,Xconst⟩,constant_of_pow (n := 2) (a := (a/(u*w^2))^3+3) (by decide) ?_⟩
  rw [eqn,map_add,map_pow,map_ofNat,Xconst]

end ConstantMordell


open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
namespace ReductionAtSeven
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev k := ZMod 7
def good : WeierstrassCurve k := ⟨0,0,0,0,3⟩
abbrev Kext := good.baseChange (RatFunc k)
private abbrev W₀ := (good.baseChange k).toAffine
private abbrev Roots := {v : k × k // v.2^2=v.1^3+3}
private theorem onCurve (a b : k) : W₀.Nonsingular a b ↔ b^2=a^3+3 := by
  have hΔ : W₀.Δ ≠ 0 := by decide +kernel
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, equation_iff]
  simp [W₀, good, WeierstrassCurve.baseChange, WeierstrassCurve.map]
private def finitePoints : W₀.Point ≃ Option Roots where
  toFun
    | .zero => none
    | .some a b h => some ⟨(a,b),(onCurve a b).mp h⟩
  invFun
    | none => .zero
    | some ⟨(a,b),h⟩ => .some a b ((onCurve a b).mpr h)
  left_inv := by rintro (_ | ⟨a,b,h⟩) <;> rfl
  right_inv := by rintro (_ | ⟨⟨a,b⟩,h⟩) <;> rfl

theorem finite_card : Nat.card W₀.Point = 13 := by
  rw [Nat.card_congr finitePoints,Nat.card_eq_fintype_card]
  decide +kernel


theorem rational_card : Nat.card Kext.toAffine.Point = 13 := by
  let φ : k →ₐ[k] RatFunc k := Algebra.ofId k (RatFunc k)
  let f : W₀.Point →+ Kext.toAffine.Point := Point.map (W' := good) φ
  have surj : Function.Surjective f := by
    rintro (_ | ⟨X,Y,h⟩)
    · exact ⟨0,map_zero f⟩
    · have he := (Kext.toAffine.equation_iff X Y).mp h.1
      have three : RatFunc.C (3:k) = (3:RatFunc k) := map_ofNat _ _
      have short : Y^2=X^3+3 := by
        simpa [Kext, good, WeierstrassCurve.baseChange, WeierstrassCurve.map, three] using he
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ConstantMordell.constant_coordinates X Y short
      have lifted : Kext.toAffine.Nonsingular (φ a) (φ b) := by
        change Kext.toAffine.Nonsingular (RatFunc.C a) (RatFunc.C b)
        rwa [ha,hb]
      have onCurve := (good.toAffine.baseChange_nonsingular φ.injective a b).mp lifted
      refine ⟨Point.some a b onCurve, ?_⟩
      change Point.some (φ a) (φ b) _ = Point.some X Y h
      simp only [Point.some.injEq]
      exact ⟨ha,hb⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨Point.map_injective φ,surj⟩)).symm.trans finite_card

end ReductionAtSeven

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

open OMA.S_mo_225213 in
theorem OMA.solution : type_of% @OMA.S_mo_225213.main := by
  have hq : genericFiber = RankCertificate234446.W := by
    ext <;> norm_num [genericFiber, model, RankCertificate234446.W, WeierstrassCurve.map]
  have hp : reducedFiber = ReductionAtSeven.good := by
    ext <;> decide +kernel
  refine ⟨by decide +kernel, ?_, ?_⟩
  · rw [hq]
    exact RankCertificate234446.function_field_independent
  · rw [hp]
    have card := ReductionAtSeven.rational_card
    exact ⟨card,fun R => by rw [← card]; exact card_nsmul_eq_zero'⟩
