import Umbral

namespace PhotonThreshold

/-- Pascal's recursion for the coefficient in the mode comparison. -/
theorem mode_coefficient {D m j : ℕ} (hm : m ≤ D) (hj : j ≤ D) (hjm : j ≤ m+1) :
    ((m+1).choose j : ℚ) / (D+1).choose j =
      ((D-m : ℕ) : ℚ) / (D+1) * ((m+1).choose j : ℚ) / D.choose j +
      ((m:ℚ)+1) / (D+1) * (m.choose j : ℚ) / D.choose j := by
  have hD := Nat.choose_mul_succ_eq D j
  have hM := Nat.choose_mul_succ_eq m j
  have castD : (D.choose j : ℚ) * (D+1) = ((D+1).choose j : ℚ) * ((D:ℚ)+1-j) := by
    have hc := congrArg (fun x : ℕ => (x:ℚ)) hD
    push_cast [Nat.cast_sub (show j ≤ D+1 by omega)] at hc
    exact hc
  have castM : (m.choose j : ℚ) * (m+1) = ((m+1).choose j : ℚ) * ((m:ℚ)+1-j) := by
    have hc := congrArg (fun x : ℕ => (x:ℚ)) hM
    push_cast [Nat.cast_sub (show j ≤ m+1 by omega)] at hc
    exact hc
  have dpos : (0:ℚ) < D.choose j := by exact_mod_cast Nat.choose_pos hj
  have spos : (0:ℚ) < (D+1).choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ D+1)
  rw [Nat.cast_sub hm]
  field_simp [dpos.ne', spos.ne', show (D:ℚ)+1 ≠ 0 by positivity]
  linear_combination ((m+1).choose j : ℚ) * castD - ((D+1).choose j : ℚ) * castM

/-- Norm inequality for one weighted step after applying the contractive lift. -/
theorem mode_norm_step {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {a b u v : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ‖u • x + v • y‖ ≤ u*a + v*b := by
  calc
    _ ≤ ‖u • x‖ + ‖v • y‖ := norm_add_le ..
    _ = u*‖x‖ + v*‖y‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)

/-- Propagation from two modes once the operator and probability step is supplied.
    The predicate P records the norm bound for fixed threshold and Bob count. -/
theorem mode_induction (P : ℕ → ℕ → Prop) {h : ℕ} (hh : 0 < h)
    (emptySector : ∀ s m, m < h → P s m) (two : ∀ m, P 2 m)
    (step : ∀ s m, h ≤ m+1 → P (s+2) (m+1) → P (s+3) m → P (s+3) (m+1)) :
    ∀ s m, P (s+2) m := by
  intro s
  induction s with
  | zero => exact two
  | succ s ih =>
    intro m
    induction m with
    | zero => exact emptySector _ _ hh
    | succ m im =>
      by_cases hmh : h ≤ m+1
      · exact step s m hmh (ih _) im
      · exact emptySector _ _ (by omega)

/-- A comparison of binomial coefficients used at the penultimate threshold. -/
theorem choose_growth (m e l : ℕ) :
    (m+e*l) * m.choose l ≤ m * (m+e).choose l := by
  cases l with
  | zero => simp
  | succ l =>
    induction e with
    | zero => simp
    | succ e ih =>
      have edge : (l+1) * m.choose (l+1) ≤ m * (m+e).choose l := by
        rw [mul_comm (l+1), Nat.choose_succ_right_eq, mul_comm m]
        exact Nat.mul_le_mul (Nat.choose_le_choose l (by omega)) (Nat.sub_le ..)
      rw [show m+(e+1) = (m+e)+1 by omega, Nat.choose_succ_succ']
      nlinarith only [ih, edge]

private theorem penultimate_linear {m b s l : ℚ} (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hs : 2 ≤ s) (hl : 0 ≤ l) (hlm : l ≤ m) :
    (s+b)/(m*s+b) * l*(2*m+b-l) ≤ 2*m+(b-1)*l := by
  have hd : 0 < m*s+b := by positivity
  have hd2 : 0 < 2*m+b := by positivity
  have hd1 : 0 < 2*m+1 := by positivity
  have hu : (s+b)/(m*s+b) ≤ (2+b)/(2*m+b) := by
    apply (div_le_div_iff₀ hd hd2).2
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm))
      (show 0 ≤ b by linarith)]
  have hA : 0 ≤ 2*m+b-l := by linarith
  have hrat : 3/(2*m+1) ≤ (b+2)/(2*m+b) := by
    apply (div_le_div_iff₀ hd1 hd2).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*m-2 by linarith)]
  have hquad : 3*l*(2*m+1-l) ≤ 2*m*(2*m+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlm) (show 0 ≤ m+1-l by linarith),
      mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm)]
  have hlow : 3*l - 2*m ≤ 3/(2*m+1)*(l*l) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd1]
    nlinarith only [hquad]
  have hmid := hlow.trans (mul_le_mul_of_nonneg_right hrat (mul_self_nonneg l))
  calc
    _ ≤ (2+b)/(2*m+b)*l*(2*m+b-l) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hl) hA
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd2] at hmid
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd2]
      nlinarith only [hmid]

/-- The absolute normalized two-term spectrum is at most one.
    Here k = m+e and b = e+1. The sign (-1)^l has unit magnitude. -/
theorem penultimate_bound {m e l s : ℕ} (hm : 1 ≤ m) (hl : l ≤ m) (hs : 2 ≤ s) :
    |(m.choose l : ℚ) / (m+e).choose l *
      (1 - ((s:ℚ)+(e+1)) / ((m:ℚ)*((m:ℚ)*s+(e+1))) *
        l*(2*(m:ℚ)+(e+1)-l))| ≤ 1 := by
  let b : ℚ := (e:ℚ)+1
  have Hm : (1:ℚ) ≤ m := by exact_mod_cast hm
  have Hl : (l:ℚ) ≤ m := by exact_mod_cast hl
  have Hs : (2:ℚ) ≤ s := by exact_mod_cast hs
  have hb : 1 ≤ b := by dsimp [b]; linarith [show (0:ℚ) ≤ e by positivity]
  have a : 0 < (m.choose l : ℚ) := by exact_mod_cast Nat.choose_pos hl
  have c : 0 < ((m+e).choose l : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : l ≤ m+e)
  have pm : (0:ℚ) < m := by linarith
  have pd : 0 < (m:ℚ)*s+b := by positivity
  let u : ℚ := ((s:ℚ)+b) / ((m:ℚ)*((m:ℚ)*s+b)) * l * (2*(m:ℚ)+b-l)
  have un : 0 ≤ u := by
    dsimp [u]
    exact mul_nonneg (by positivity) (by linarith)
  have lin := penultimate_linear Hm hb Hs (show (0:ℚ) ≤ l by positivity) Hl
  have ub : u * m ≤ 2*(m:ℚ)+(e:ℚ)*l := by
    dsimp [u]
    convert lin using 1
    · field_simp [pm.ne', pd.ne']
      ring
    · dsimp [b]; ring
  have grow : ((m:ℚ)+(e:ℚ)*l)*m.choose l ≤ (m:ℚ)*(m+e).choose l := by
    exact_mod_cast choose_growth m e l
  have lower : (m.choose l:ℚ)*u ≤ (m.choose l:ℚ)+(m+e).choose l := by
    apply le_of_mul_le_mul_right (a := (m:ℚ)) _ pm
    nlinarith only [mul_le_mul_of_nonneg_right ub a.le, grow]
  have monot : (m.choose l:ℚ) ≤ (m+e).choose l := by
    exact_mod_cast Nat.choose_le_choose l (by omega : m ≤ m+e)
  change |(m.choose l : ℚ) / (m+e).choose l * (1-u)| ≤ 1
  rw [div_mul_eq_mul_div, abs_div, abs_of_pos c, div_le_one c, abs_le]
  constructor
  · linarith only [lower]
  · nlinarith only [monot, mul_nonneg a.le un]

private theorem choose_ratio_lower {a c : ℕ} (ha : 0 < a) :
    ∀ {d : ℕ}, d ≤ a →
    (1 + (c : ℚ)/a)^d * a.choose d ≤ (a+c).choose d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    have hda : d ≤ a := by omega
    have hdc : d ≤ a+c := by omega
    have A : (0:ℚ) < a := by exact_mod_cast ha
    have D : (0:ℚ) < (d:ℚ)+1 := by positivity
    have hrec (z : ℕ) (hz : d ≤ z) :
        (z.choose (d+1) : ℚ) * ((d:ℚ)+1) = (z.choose d : ℚ) * ((z:ℚ)-d) := by
      have eqn := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_succ_right_eq z d)
      push_cast [Nat.cast_sub hz] at eqn
      exact eqn
    have hs : (1+(c:ℚ)/a)*((a:ℚ)-d) ≤ ((a+c:ℕ):ℚ)-d := by
      push_cast
      field_simp [A]
      apply (div_le_iff₀ A).2
      nlinarith only [show (0:ℚ) ≤ (c:ℚ)*d by positivity]
    have hz : 0 ≤ (1+(c:ℚ)/a)^d * (a.choose d : ℚ) := by positivity
    apply le_of_mul_le_mul_right (a := (d:ℚ)+1) _ D
    calc
      _ = ((1+(c:ℚ)/a)^d * a.choose d) * ((1+(c:ℚ)/a)*((a:ℚ)-d)) := by
        rw [pow_succ]
        linear_combination (1+(c:ℚ)/a)^d * (1+(c:ℚ)/a) * hrec a hda
      _ ≤ ((a+c).choose d : ℚ) * (((a+c:ℕ):ℚ)-d) :=
        (mul_le_mul_of_nonneg_left hs hz).trans
          (mul_le_mul_of_nonneg_right (ih hda) (sub_nonneg.mpr (by exact_mod_cast hdc)))
      _ = _ := (hrec (a+c) hdc).symm

private theorem quadratic_growth {z : ℚ} (hz : 0 ≤ z) (b : ℕ) :
    1+((b:ℚ)+2)*z+(((b:ℚ)+2)*z)^2/4 ≤ (1+z)^(b+2) := by
  induction b with
  | zero => norm_num; nlinarith
  | succ b ih =>
    rw [Nat.cast_succ]
    rw [pow_succ (1+z) (b+2)]
    calc
      _ ≤ (1+((b:ℚ)+2)*z+(((b:ℚ)+2)*z)^2/4)*(1+z) := by
        nlinarith only [show 0 ≤ (b:ℚ)*z^2 by positivity, sq_nonneg z,
          show 0 ≤ (((b:ℚ)+2)*z)^2*z by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)

/-- The auxiliary h = 2 eigenvalue in the factorized binomial formula has
    absolute value at most one. Here a = m-1, e = k-m, d = m-ell. -/
theorem second_row_bound {a e d : ℕ} (ha : 0 < a) (hd : d ≤ a) :
    let b : ℚ := (a:ℚ)+e
    let n : ℚ := a+b
    let x : ℚ := (d:ℚ)*(d+e+1)/a
    let r : ℚ := (a.choose d : ℚ)/(a+(d+e+1)).choose d
    |1-(n+1)/(b*(b+1))*((e:ℚ)+n*x)*r| ≤ 1 := by
  dsimp only
  let b : ℚ := (a:ℚ)+e
  let n : ℚ := a+b
  let c := d+e+1
  let z : ℚ := (c:ℚ)/a
  let x : ℚ := d*z
  let A : ℚ := a.choose d
  let B : ℚ := (a+c).choose d
  have ap : (0:ℚ) < a := by exact_mod_cast ha
  have ep : (0:ℚ) ≤ e := by positivity
  have bp : 0 < b := by dsimp [b]; positivity
  have np : 0 ≤ n := by dsimp [n]; positivity
  have zp : 0 ≤ z := by dsimp [z]; positivity
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have Ap : 0 < A := by dsimp [A]; exact_mod_cast Nat.choose_pos hd
  have Bp : 0 < B := by
    dsimp [B]
    exact_mod_cast Nat.choose_pos (by omega : d ≤ a+c)
  have xeq : x = (d:ℚ)*(d+e+1)/a := by dsimp [x,z,c]; push_cast; ring
  change |1-(n+1)/(b*(b+1))*((e:ℚ)+n*((d:ℚ)*(d+e+1)/a))*(A/B)| ≤ 1
  rw [← xeq, abs_le]
  have nonneg : 0 ≤ (n+1)/(b*(b+1))*((e:ℚ)+n*x)*(A/B) := by positivity
  refine ⟨?_, by linarith⟩
  suffices upper : (n+1)/(b*(b+1))*((e:ℚ)+n*x)*(A/B) ≤ 2 by linarith
  by_cases hd1 : d = 1
  · subst d
    obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    dsimp [A,B,c,x,z,b,n]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    have hw : 0 ≤ (w:ℚ) := by positivity
    have hden : 0 < (w:ℚ)+1 := by positivity
    field_simp
    apply (div_le_iff₀ (by positivity)).2
    have pospoly : 0 ≤ 2*(w:ℚ)*(w+1)^2 + e*(w+3) + (e:ℚ)^2*(w+4) + (e:ℚ)^3 := by positivity
    nlinarith only [mul_nonneg hden.le pospoly]
  · have major : (e:ℚ)+n*x ≤ b*(B/A) := by
      by_cases hd0 : d = 0
      · subst d
        simp [x,A,B,b]
      · obtain ⟨j, hj⟩ : ∃ j : ℕ, d = j+2 := ⟨d-2, by omega⟩
        have power := quadratic_growth zp j
        have grow : (1+z)^d * A ≤ B := choose_ratio_lower (c := c) ha hd
        have bound : 1+x+x^2/4 ≤ B/A := by
          apply (le_div_iff₀ Ap).2
          apply le_trans _ grow
          apply mul_le_mul_of_nonneg_right _ Ap.le
          simpa only [x, hj, Nat.cast_add, Nat.cast_ofNat] using power
        have h1 : 1+x ≤ B/A := by linarith only [bound, sq_nonneg x]
        have h2 : 2*x ≤ B/A := by nlinarith only [bound, sq_nonneg (1-x/2)]
        have comb := add_le_add (mul_le_mul_of_nonneg_left h1 ep)
          (mul_le_mul_of_nonneg_left h2 ap.le)
        dsimp [b,n] at *
        linarith only [comb]
    have pref : n+1 ≤ 2*(b+1) := by dsimp [n,b]; linarith
    have raw := (mul_le_mul_of_nonneg_right pref (show 0 ≤ (e:ℚ)+n*x by positivity)).trans
      (mul_le_mul_of_nonneg_left major (show 0 ≤ 2*(b+1) by positivity))
    have hdB : 0 < b*(b+1)*B := by positivity
    have high := mul_le_mul_of_nonneg_right raw Ap.le
    field_simp [Ap.ne'] at high
    field_simp [bp, Bp, show 0 < b+1 by positivity]
    apply (div_le_iff₀ hdB).2
    linarith only [high]

end PhotonThreshold

#print axioms PhotonThreshold.mode_coefficient
#print axioms PhotonThreshold.penultimate_bound
#print axioms PhotonThreshold.second_row_bound

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declName in [``PhotonThreshold.mode_coefficient, ``PhotonThreshold.mode_norm_step,
      ``PhotonThreshold.mode_induction, ``PhotonThreshold.penultimate_bound,
      ``PhotonThreshold.second_row_bound] do
    let used ← Lean.collectAxioms declName
    unless (used.filter fun name => !(allowed.contains name)).isEmpty do
      throwError "Unexpected axiom in {declName}"
