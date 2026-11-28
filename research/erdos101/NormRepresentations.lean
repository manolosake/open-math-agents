import Mathlib

/-!
# Positive gap pairs for the quadratic form x²+xy+y²

A four-point line on a quartic graph with integral abscissae leads to ordered
positive gaps. The classical divisor formula of M. D. Hirschhorn, equation (3)
in Three classical results on representations of a number, counts signed pairs.
Here we relate those two counting conventions, keeping the boundary when the
represented number is a square.
-/

namespace Erdos101.NormRepresentations

def form (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2

abbrev Signed (m : ℕ) := {v : ℤ × ℤ // form v = m}
abbrev Chamber (m : ℕ) := {v : ℤ × ℤ // form v = m ∧ 0 < v.1 ∧ 0 ≤ v.2}
abbrev Positive (m : ℕ) := {v : ℤ × ℤ // form v = m ∧ 0 < v.1 ∧ 0 < v.2}

private def turn (i : Fin 6) (x y : ℤ) : ℤ × ℤ :=
  ![(x,y), (-y,x+y), (-x-y,x), (-x,-y), (y,-x-y), (x+y,-x)] i

private theorem form_turn (i : Fin 6) (x y : ℤ) : form (turn i x y) = form (x,y) := by
  fin_cases i <;> simp [turn, form] <;> ring

private theorem distinguish {i j : Fin 6} {x y a b : ℤ}
    (hx : 0 < x) (hy : 0 ≤ y) (ha : 0 < a) (hb : 0 ≤ b)
    (he : turn i x y = turn j a b) : i = j ∧ x = a ∧ y = b := by
  fin_cases i <;> fin_cases j <;> simp [turn, Prod.ext_iff] at he ⊢ <;> omega

private theorem representative (x y : ℤ) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ (i : Fin 6) (a b : ℤ), 0 < a ∧ 0 ≤ b ∧ turn i a b = (x,y) := by
  by_cases hx : 0 < x
  · by_cases hy : 0 ≤ y
    · exact ⟨0, x, y, hx, hy, rfl⟩
    · by_cases hs : 0 ≤ x + y
      · refine ⟨5, -y, x+y, by omega, hs, ?_⟩
        simp [turn]
      · refine ⟨4, -x-y, x, by omega, by omega, ?_⟩
        simp [turn]
  · by_cases hy : 0 < y
    · by_cases hs : 0 < x + y
      · refine ⟨1, x+y, -x, hs, by omega, ?_⟩
        simp [turn]
      · refine ⟨2, y, -x-y, hy, by omega, ?_⟩
        simp [turn]
        omega
    · by_cases hneg : x < 0
      · refine ⟨3, -x, -y, by omega, by omega, ?_⟩
        simp [turn]
      · refine ⟨4, -x-y, x, by omega, by omega, ?_⟩
        simp [turn]

private def orbit {m : ℕ} (u : Fin 6 × Chamber m) : Signed m :=
  ⟨turn u.1 u.2.val.1 u.2.val.2, (form_turn _ _ _).trans u.2.property.1⟩

private theorem orbit_bijective {m : ℕ} (hm : 0 < m) : Function.Bijective (@orbit m) := by
  constructor
  · rintro ⟨i, ⟨⟨x,y⟩, hx⟩⟩ ⟨j, ⟨⟨a,b⟩, ha⟩⟩ he
    obtain ⟨rfl, rfl, rfl⟩ := distinguish hx.2.1 hx.2.2 ha.2.1 ha.2.2 (congrArg Subtype.val he)
    rfl
  · rintro ⟨⟨x,y⟩, hf⟩
    have hn : x ≠ 0 ∨ y ≠ 0 := by
      by_contra! hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [form] at hf
      omega
    obtain ⟨i,a,b,ha,hb,he⟩ := representative x y hn
    have hv : form (a,b) = m := (form_turn i a b).symm.trans ((congrArg form he).trans hf)
    exact ⟨(i, ⟨(a,b), hv, ha, hb⟩), Subtype.ext he⟩

theorem signed_eq_six_chambers {m : ℕ} (hm : 0 < m) :
    Nat.card (Signed m) = 6 * Nat.card (Chamber m) := by
  rw [← Nat.card_congr (Equiv.ofBijective orbit (orbit_bijective hm)), Nat.card_prod]
  simp

private abbrev Axis (m : ℕ) := {x : ℤ // 0 < x ∧ x ^ 2 = m}

private instance axis_subsingleton (m : ℕ) : Subsingleton (Axis m) := ⟨by
  intro a b
  apply Subtype.ext
  apply (mul_self_inj a.property.1.le b.property.1.le).mp
  simpa only [pow_two] using a.property.2.trans b.property.2.symm⟩

private theorem axis_nonempty {m : ℕ} (hm : 0 < m) : Nonempty (Axis m) ↔ IsSquare m := by
  constructor
  · rintro ⟨⟨x, hx, he⟩⟩
    refine ⟨x.toNat, ?_⟩
    have hc : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx.le
    exact_mod_cast (show (m : ℤ) = (x.toNat : ℤ) * (x.toNat : ℤ) by
      rw [hc, ← sq]
      exact he.symm)
  · rintro ⟨x, he⟩
    have hx : 0 < x := by
      by_contra! h
      have : x = 0 := by omega
      simp [this] at he
      omega
    exact ⟨⟨(x : ℤ), by exact_mod_cast hx,
      by exact_mod_cast (show x ^ 2 = m by simpa only [pow_two] using he.symm)⟩⟩

private theorem axis_card {m : ℕ} (hm : 0 < m) :
    Nat.card (Axis m) = if IsSquare m then 1 else 0 := by
  classical
  by_cases hs : IsSquare m
  · simpa [hs] using Nat.card_of_subsingleton ((axis_nonempty hm).mpr hs).some
  · let : IsEmpty (Axis m) := ⟨fun a => hs ((axis_nonempty hm).mp ⟨a⟩)⟩
    simp [hs]

private theorem positive_bounds {m : ℕ} (p : Positive m) :
    p.val.1.toNat < m + 1 ∧ p.val.2.toNat < m + 1 := by
  obtain ⟨⟨x,y⟩,hf,hx,hy⟩ := p
  change x ^ 2 + x*y + y ^ 2 = (m : ℤ) at hf
  change 0 < x at hx
  change 0 < y at hy
  have hxy := mul_nonneg hx.le hy.le
  have h1 : x ≤ (m : ℤ) := by nlinarith [sq_nonneg (x-1), sq_nonneg y]
  have h2 : y ≤ (m : ℤ) := by nlinarith [sq_nonneg (y-1), sq_nonneg x]
  change x.toNat < m+1 ∧ y.toNat < m+1
  omega

private instance positive_finite (m : ℕ) : Finite (Positive m) := by
  let f (p : Positive m) : Fin (m+1) × Fin (m+1) :=
    (⟨_, (positive_bounds p).1⟩, ⟨_, (positive_bounds p).2⟩)
  apply Finite.of_injective f
  rintro ⟨⟨x,y⟩,hf,hx,hy⟩ ⟨⟨a,b⟩,hg,ha,hb⟩ he
  have h1 : x.toNat = a.toNat := congrArg (fun t => ((t : Fin (m+1) × Fin (m+1)).1).val) he
  have h2 : y.toNat = b.toNat := congrArg (fun t => ((t : Fin (m+1) × Fin (m+1)).2).val) he
  change 0 < x at hx
  change 0 < y at hy
  change 0 < a at ha
  change 0 < b at hb
  apply Subtype.ext
  change (x,y) = (a,b)
  exact Prod.ext (show x = a by omega) (show y = b by omega)

private def enter {m : ℕ} : Positive m ⊕ Axis m → Chamber m
  | .inl p => ⟨p.val, p.property.1, p.property.2.1, p.property.2.2.le⟩
  | .inr a => ⟨(a.val, 0), by simpa [form] using a.property.2, a.property.1, le_rfl⟩

private theorem enter_bijective (m : ℕ) : Function.Bijective (@enter m) := by
  constructor
  · intro u v h
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        have he : p.val = q.val := congrArg (fun z : Chamber m => z.val) h
        exact congrArg Sum.inl (Subtype.ext he)
      | inr a =>
        have he : p.val.2 = 0 := congrArg (fun z : Chamber m => z.val.2) h
        exact (p.property.2.2.ne' he).elim
    | inr a =>
      cases v with
      | inl p =>
        have he : p.val.2 = 0 := congrArg (fun z : Chamber m => z.val.2) h.symm
        exact (p.property.2.2.ne' he).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Chamber m => z.val.1) h))
  · rintro ⟨⟨x,y⟩, hf, hx, hy⟩
    change 0 ≤ y at hy
    rcases hy.eq_or_lt with he | hpos
    · subst y
      have hsq : x ^ 2 = m := by simpa [form] using hf
      exact ⟨.inr ⟨x, hx, hsq⟩, rfl⟩
    · exact ⟨.inl ⟨(x,y), hf, hx, hpos⟩, rfl⟩

/-- Each strictly positive ordered pair contributes six signed pairs. A positive square
has six further solutions on the boundaries of the sectors. -/
theorem signed_eq_six_positive {m : ℕ} (hm : 0 < m) :
    Nat.card (Signed m) = 6 * (Nat.card (Positive m) + if IsSquare m then 1 else 0) := by
  rw [signed_eq_six_chambers hm, ← Nat.card_congr (Equiv.ofBijective enter (enter_bijective m)),
      Nat.card_sum, axis_card hm]

/-- Number of positive divisors in one residue class modulo three. -/
def divisorsModThree (m r : ℕ) : ℕ := (m.divisors.filter (fun d => d % 3 = r)).card

/-- Translate Hirschhorn's signed identity into the exact count of positive ordered gaps. -/
theorem positive_divisor_identity {m : ℕ} (hm : 0 < m)
    (h : (Nat.card (Signed m) : ℤ) =
      6 * ((divisorsModThree m 1 : ℤ) - divisorsModThree m 2)) :
    (Nat.card (Positive m) : ℤ) = (divisorsModThree m 1 : ℤ) - divisorsModThree m 2 -
      (if IsSquare m then 1 else 0) := by
  have hc := signed_eq_six_positive hm
  by_cases hs : IsSquare m <;> simp [hs] at hc ⊢ <;> omega

theorem positive_le_divisors_of_signed_identity {m : ℕ} (hm : 0 < m)
    (h : (Nat.card (Signed m) : ℤ) =
      6 * ((divisorsModThree m 1 : ℤ) - divisorsModThree m 2)) :
    Nat.card (Positive m) ≤ m.divisors.card := by
  have he := positive_divisor_identity hm h
  have hd : divisorsModThree m 1 ≤ m.divisors.card := Finset.card_filter_le _ _
  by_cases hs : IsSquare m <;> simp [hs] at he <;> omega

end Erdos101.NormRepresentations
