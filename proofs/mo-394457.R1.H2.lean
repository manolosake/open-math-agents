import OMAReductions.R_mo_394457_R1

/-!
For primes congruent to 11 modulo 12, cubing permutes the field and
the quadratic character of -1 is -1. Summing the sizes of the square
fibres gives exactly p affine points on each exceptional-j curve.
The arithmetic progression supplies primes above either discriminant
and above any prescribed lower bound.
-/

open OMA.S_mo_394457 Finset

private theorem sum_residues {p : ℕ} [Fact p.Prime] (f : ZMod p → ℤ) :
    (∑ n ∈ range p, f n) = ∑ x : ZMod p, f x := by
  apply Finset.sum_bij' (fun (n : ℕ) _ => (n : ZMod p)) (fun (x : ZMod p) _ => x.val)
  · simp
  · intro x _; exact mem_range.mpr x.val_lt
  · intro n hn; exact ZMod.val_natCast_of_lt (mem_range.mp hn)
  · intro x _; exact ZMod.natCast_zmod_val x
  · simp

private theorem affine_formula {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (A B : ℤ) :
    (affineCount p A B : ℤ) =
      (∑ x : ZMod p, quadraticChar (ZMod p) (x^3 + (A : ZMod p)*x + B)) + p := by
  classical
  have fiber (t : ZMod p) :
      (∑ y : ZMod p, (if y^2 = t then (1:ℤ) else 0)) = quadraticChar (ZMod p) t + 1 := by
    convert quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).trans_ne hp2) t using 1
    simp [Finset.sum_boole]
  unfold affineCount
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  change (∑ n ∈ range p, ∑ m ∈ range p, if (m : ZMod p)^2 =
    (n : ZMod p)^3 + (A : ZMod p)*n + B then (1:ℤ) else 0) = _
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p, if y^2 = x^3 + (A : ZMod p)*x + B then (1:ℤ) else 0 := by
      rw [← sum_residues]
      apply Finset.sum_congr rfl
      intro x _
      exact sum_residues (p := p) (fun y : ZMod p => if y^2 = (x : ZMod p)^3 + (A : ZMod p)*x + B then 1 else 0)
    _ = _ := by simp_rw [fiber]; simp [Finset.sum_add_distrib, ZMod.card]

private theorem cube_bijective {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x^3) := by
  let k : ℕ := 2*(p/3)+1
  have hex : 3*k = (p-1)*2+1 := by dsimp [k]; omega
  have inv (x : ZMod p) : x^(3*k) = x := by
    by_cases hx : x = 0
    · subst x; simp [k]
    rw [hex, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx]; simp
  exact ⟨(show Function.LeftInverse (fun y : ZMod p => y^k) _ from
    fun x => by simpa only [← pow_mul] using inv x).injective,
    fun y => ⟨y^k, by simpa only [← pow_mul, Nat.mul_comm k 3] using inv y⟩⟩

private theorem zero_j_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) (B : ℤ) :
    affineCount p 0 B = p := by
  have hxy : Function.Bijective (fun x : ZMod p => x^3 + (B : ZMod p)) :=
    (Equiv.addRight (B : ZMod p)).bijective.comp (cube_bijective hp3)
  have hz := hxy.sum_comp (quadraticChar (ZMod p))
  have hc := quadraticChar_sum_zero (F := ZMod p) ((ZMod.ringChar_zmod_n p).trans_ne hp2)
  have h := affine_formula hp2 0 B
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  rw [hz, hc, zero_add] at h
  exact_mod_cast h

private theorem j1728_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp4 : p % 4 = 3) (A : ℤ) :
    affineCount p A 0 = p := by
  have hneg : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4)
  let f := fun x : ZMod p => quadraticChar (ZMod p) (x^3 + (A : ZMod p)*x)
  have hodd (x : ZMod p) : f (-x) = -f x := by
    have e : (-x)^3 + (A : ZMod p)*(-x) = (-1)*(x^3+(A : ZMod p)*x) := by ring
    dsimp [f]; rw [e, map_mul, hneg, neg_one_mul]
  have hs := Equiv.sum_comp (Equiv.neg (ZMod p)) f
  change (∑ x : ZMod p, f (-x)) = ∑ x : ZMod p, f x at hs
  simp_rw [hodd] at hs
  rw [Finset.sum_neg_distrib] at hs
  have hz : ∑ x : ZMod p, f x = 0 := by omega
  have h := affine_formula hp2 A 0
  simp only [Int.cast_zero, add_zero] at h
  change (affineCount p A 0 : ℤ) = (∑ x : ZMod p, f x) + p at h
  rw [hz, zero_add] at h
  exact_mod_cast h

private theorem mixed_good_primes (a b : ℤ) (h0 : IsMinimalShortModel 0 b)
    (h1728 : IsMinimalShortModel a 0) (N : ℕ) :
    ∃ p > N, p.Prime ∧ 5 ≤ p ∧ p % 12 = 11 ∧
      ¬ (p : ℤ) ∣ 4 * (0:ℤ)^3 + 27*b^2 ∧
      ¬ (p : ℤ) ∣ 4*a^3 + 27*(0:ℤ)^2 ∧
      affineCount p 0 b = p ∧ affineCount p a 0 = p := by
  let d0 : ℤ := 4*(0:ℤ)^3 + 27*b^2
  let d1728 : ℤ := 4*a^3 + 27*(0:ℤ)^2
  obtain ⟨p, hlarge, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (max N 5) (max d0.natAbs d1728.natAbs)) (q := 12) (a := 11) (by decide) (by decide)
  have hp12 : p % 12 = 11 := hmod
  let : Fact p.Prime := ⟨hp⟩
  have avoid {z : ℤ} (hz : z ≠ 0) (hlt : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
    intro h
    have ha : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) ha)
  exact ⟨p, by omega, hp, by omega, hp12, avoid h0.1 (show d0.natAbs < p by omega),
    avoid h1728.1 (show d1728.natAbs < p by omega),
    zero_j_count (p := p) (by omega) (by omega) b, j1728_count (p := p) (by omega) (by omega) a⟩

theorem OMA.solution : OMA.R_mo_394457_R1.H2 :=
  mixed_good_primes
