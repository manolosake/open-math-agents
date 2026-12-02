import OMAReductions.R_mo_394457_R1

/-!
# Equal j-invariants give infinitely many matching good primes

Over a finite field the coordinate scaling `(x,y) ↦ (u²x,u³y)` transports
short Weierstrass models whose coefficients differ by `u⁴` and `u⁶`.
To realize an nth root of `b/a` outside prescribed prime divisors, take
`t = 6Dab` and a prime divisor of `a b^(n-1) t^n - 1`; then `bt` works.
For `A = 0` use sixth roots, for `B = 0` use fourth roots, and otherwise
use a square root of `AB'/(A'B)`. The argument allows any nonzero exclusion
integer `D`, hence in particular the product of any finite set of primes.
-/

open OMA.S_mo_394457

private def pointSet (p : ℕ) (A B : ℤ) :=
  ((Finset.range p ×ˢ Finset.range p).filter fun xy : ℕ × ℕ =>
    (xy.2 : ZMod p) ^ 2 = (xy.1 : ZMod p) ^ 3 + (A : ZMod p) * xy.1 + B)

private def scale {p : ℕ} (u : ZMod p) (xy : ℕ × ℕ) : ℕ × ℕ :=
  ((u ^ 2 * (xy.1 : ZMod p)).val, (u ^ 3 * (xy.2 : ZMod p)).val)

private theorem scale_mem {p : ℕ} [Fact p.Prime] {A B A' B' : ℤ} {u : ZMod p}
    (hA : (A' : ZMod p) = u ^ 4 * A) (hB : (B' : ZMod p) = u ^ 6 * B)
    (xy : ℕ × ℕ) (h : xy ∈ pointSet p A B) : scale u xy ∈ pointSet p A' B' := by
  simp only [pointSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
  refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
  simp only [scale, ZMod.natCast_zmod_val, hA, hB]
  linear_combination u ^ 6 * h.2

private theorem undo_scale {p : ℕ} [Fact p.Prime] {A B : ℤ} {u v : ZMod p}
    (huv : v * u = 1) (xy : ℕ × ℕ) (h : xy ∈ pointSet p A B) : scale v (scale u xy) = xy := by
  simp only [pointSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
  have undo (n k : ℕ) (hn : n < p) : (v ^ k * (u ^ k * (n : ZMod p))).val = n := by
    rw [← mul_assoc, ← mul_pow, huv, one_pow, one_mul, ZMod.val_cast_of_lt hn]
  apply Prod.ext
  · simpa only [scale, ZMod.natCast_zmod_val] using undo xy.1 2 h.1.1
  · simpa only [scale, ZMod.natCast_zmod_val] using undo xy.2 3 h.1.2

private theorem affineCount_scale {p : ℕ} [Fact p.Prime] {A B A' B' : ℤ} {u : ZMod p}
    (hu : u ≠ 0) (hA : (A' : ZMod p) = u ^ 4 * A) (hB : (B' : ZMod p) = u ^ 6 * B) :
    affineCount p A B = affineCount p A' B' := by
  have invA : (A : ZMod p) = u⁻¹ ^ 4 * A' := by rw [hA, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu]; simp
  have invB : (B : ZMod p) = u⁻¹ ^ 6 * B' := by rw [hB, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu]; simp
  change (pointSet p A B).card = (pointSet p A' B').card
  exact Finset.card_bij' (fun x _ => scale u x) (fun x _ => scale u⁻¹ x)
    (scale_mem hA hB) (scale_mem invA invB)
    (undo_scale (inv_mul_cancel₀ hu)) (undo_scale (mul_inv_cancel₀ hu))


/-- Outside the divisors of any given nonzero integer, a nonzero rational
number has an nth root modulo some prime, for each positive n. -/
private theorem root_prime (D a b : ℤ) (e : ℕ) (hD : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (D : ZMod p) ≠ 0 ∧ (a : ZMod p) ≠ 0 ∧
      (b : ZMod p) ≠ 0 ∧ ∃ u : ZMod p, u ≠ 0 ∧ (a : ZMod p) * u ^ (e + 1) = b := by
  let t := 6 * D * a * b
  let c := a * b ^ e
  let N := c * t ^ (e + 1) - 1
  have ht : t ≠ 0 := by dsimp [t]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hD) ha) hb
  have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hb)
  have hnon : c * t ^ (e + 1) ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ht)
  have hthree : (3 : ℤ) ∣ c * t ^ (e + 1) := by
    refine ⟨2 * D * a * b * c * t ^ e, ?_⟩
    rw [pow_succ]; dsimp [t]; ring
  have hN : N.natAbs ≠ 1 := by
    intro h
    rcases Int.natAbs_eq_iff.mp h with h | h <;> dsimp [N] at h <;> omega
  obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN
  let : Fact p.Prime := ⟨hp⟩
  have hdvd : (p : ℤ) ∣ N := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpN)
  have hmod : (c : ZMod p) * (t : ZMod p) ^ (e + 1) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hdvd
    dsimp only [N] at h
    push_cast at h
    exact sub_eq_zero.mp h
  have ht' : (t : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hmod
  have hprod : (6 : ZMod p) * (D : ZMod p) * (a : ZMod p) * (b : ZMod p) ≠ 0 := by
    simpa [t] using ht'
  have h6 : (6 : ZMod p) ≠ 0 := fun h => hprod (by simp [h])
  have hpn6 : ¬ p ∣ 6 := fun h => h6 ((ZMod.natCast_eq_zero_iff 6 p).mpr h)
  have hp2 : p ≠ 2 := by rintro rfl; exact hpn6 (by decide : 2 ∣ 6)
  have hp3 : p ≠ 3 := by rintro rfl; exact hpn6 (by decide : 3 ∣ 6)
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  have hD' : (D : ZMod p) ≠ 0 := fun h => hprod (by simp [h])
  have ha' : (a : ZMod p) ≠ 0 := fun h => hprod (by simp [h])
  have hb' : (b : ZMod p) ≠ 0 := fun h => hprod (by simp [h])
  refine ⟨p, hp, by have := hp.two_le; omega, hD', ha', hb', (b : ZMod p) * t, mul_ne_zero hb' ht', ?_⟩
  have hcert : (a : ZMod p) * (b : ZMod p) ^ e * (t : ZMod p) ^ (e + 1) = 1 := by
    simpa [c] using hmod
  calc (a : ZMod p) * ((b : ZMod p) * t) ^ (e + 1) =
      ((a : ZMod p) * (b : ZMod p) ^ e * (t : ZMod p) ^ (e + 1)) * b := by
        rw [mul_pow, pow_succ (b : ZMod p)]; ring
    _ = b := by rw [hcert, one_mul]

theorem OMA.solution : OMA.R_mo_394457_R1.H1 := by
  intro A B A' B' hE hE' same D hD
  let K := D * (4 * A ^ 3 + 27 * B ^ 2) * (4 * A' ^ 3 + 27 * B' ^ 2)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero hD hE.1) hE'.1
  have finish (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hn : (K : ZMod p) ≠ 0)
      (u : ZMod p) (hu : u ≠ 0) (hA : (A' : ZMod p) = u ^ 4 * A)
      (hB : (B' : ZMod p) = u ^ 6 * B) :
      ∃ p : ℕ, ¬ (p : ℤ) ∣ D ∧ p.Prime ∧ 5 ≤ p ∧
    ¬ (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧ ¬ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 ∧
    affineCount p A B = affineCount p A' B' := by
    let : Fact p.Prime := ⟨hp⟩
    have hprod : (D : ZMod p) * ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) *
        ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ZMod p) ≠ 0 := by
      simpa only [K, Int.cast_mul] using hn
    obtain ⟨⟨hd, he⟩, he'⟩ := (mul_ne_zero_iff.mp hprod).imp_left mul_ne_zero_iff.mp
    exact ⟨p, fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h), hp, h5,
      fun h => he ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h),
      fun h => he' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h), affineCount_scale hu hA hB⟩
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun h => hE.1 (by simp [hA, h])
    have hA' : A' = 0 := by
      by_contra h
      exact (mul_ne_zero (pow_ne_zero 3 h) (pow_ne_zero 2 hB)) (by simpa [hA] using same.symm)
    have hB' : B' ≠ 0 := fun h => hE'.1 (by simp [hA', h])
    obtain ⟨p, hp, h5, hn, _, _, u, hu, hroot⟩ := root_prime K B B' 5 hK hB hB'
    exact finish p hp h5 hn u hu (by simp [hA, hA']) (by simpa [mul_comm] using hroot.symm)
  by_cases hB : B = 0
  · have hB' : B' = 0 := by
      by_contra h
      exact (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 h)) (by simpa [hB] using same)
    have hA' : A' ≠ 0 := fun h => hE'.1 (by simp [hB', h])
    obtain ⟨p, hp, h5, hn, _, _, u, hu, hroot⟩ := root_prime K A A' 3 hK hA hA'
    exact finish p hp h5 hn u hu (by simpa [mul_comm] using hroot.symm) (by simp [hB, hB'])
  have hA' : A' ≠ 0 := by
    intro h
    have hb : B' = 0 := by
      by_contra hb
      exact (mul_ne_zero (pow_ne_zero 3 hA) (pow_ne_zero 2 hb)) (by simpa [h] using same)
    exact hE'.1 (by simp [h, hb])
  have hB' : B' ≠ 0 := by
    intro h
    exact (mul_ne_zero (pow_ne_zero 3 hA') (pow_ne_zero 2 hB)) (by simpa [h] using same.symm)
  obtain ⟨p, hp, h5, hn, hden, hnum, u, hu, hroot⟩ :=
    root_prime K (A' * B) (A * B') 1 hK (mul_ne_zero hA' hB) (mul_ne_zero hA hB')
  let : Fact p.Prime := ⟨hp⟩
  push_cast at hden hnum hroot
  change ((A' : ZMod p) * B) * u ^ 2 = (A : ZMod p) * B' at hroot
  have hgeom : (A : ZMod p) ^ 3 * (B' : ZMod p) ^ 2 = (A' : ZMod p) ^ 3 * (B : ZMod p) ^ 2 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) same
  have ha4 : (A' : ZMod p) = u ^ 4 * A := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hden)
    calc (A' : ZMod p) * ((A' : ZMod p) * B) ^ 2 = (A : ZMod p) * ((A : ZMod p) * B') ^ 2 := by
          linear_combination -hgeom
      _ = (A : ZMod p) * (((A' : ZMod p) * B) * u ^ 2) ^ 2 := by rw [hroot]
      _ = _ := by ring
  apply finish p hp h5 hn u hu ha4
  apply mul_left_cancel₀ (mul_ne_zero_iff.mp hnum).1
  calc (A : ZMod p) * B' = ((A' : ZMod p) * B) * u ^ 2 := hroot.symm
    _ = _ := by rw [ha4]; ring
