import research.erdos1052.PrimitiveSeedOrders

/-!
# Exponents divisible by the radical of the fixed core

Write a = 2^s d u, with d u odd and every core prime dividing d.
For each divisor t of u the seed has cyclotomic index 2^(s+1) d t.
Once this index is large enough, it supplies a pure support prime
larger than the index itself. Two distinct indices give the exact
registered witness. For bounded pairs, a sufficiently large exponent
of this form has u equal to one or prime, independently of the size
or number of the prime powers in the core.
-/

namespace Erdos1052.ForcedCore

def coreRadical (c : ℕ) : ℕ := supportProd c.primeFactors

def radicalIndexThreshold (c B : ℕ) : ℕ := max B (2*c).factorial

theorem large_proper_cofactor_divisor_forces_pair {c B s d u t : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (hB : 3≤B)
    (odd : Odd (d*u)) (cover : ∀ p ∈ c.primeFactors, p ∣ d)
    (div : t ∣ u) (proper : t<u) (large : radicalIndexThreshold c B < 2^s*d*t) :
    ∃ q r : ℕ, PureSeedExample c (2^s*(d*u)) S q r ∧ B < min q r := by
  let f := fun w : ℕ => 2^(s+1)*(d*w)
  have dp := Nat.pos_of_mul_pos_right odd.pos
  have inc : f t < f u := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left proper dp) (by positivity)
  have idx {w : ℕ} (hd : w ∣ u) : f w ∈ (2*(2^s*(d*u))).divisors \ (2^s*(d*u)).divisors := by
    exact oddpart_divisor_gives_index odd (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ hd,odd.pos.ne'⟩)
  have low : 2^s*d*t ≤ f t := by
    have eq : f t = 2*(2^s*d*t) := by dsimp [f]; rw [pow_succ]; ring
    rw [eq]
    omega
  have big := large.trans_le low
  have loB : B ≤ f t := (le_max_left _ _).trans big.le
  have loF : (2*c).factorial < f t := (le_max_right _ _).trans_lt big
  have outside {w : ℕ} (hi : (2*c).factorial<w) : ¬ w ∣ (2*c).factorial :=
    fun dv => hi.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) dv)
  have covered (p : ℕ) (hp : p ∈ c.primeFactors) (w : ℕ) : p ∣ f w :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (cover p hp) _) _
  exact two_core_multiple_indices_force_pure_pair D hc hB inc.ne (idx div) (idx (dvd_refl _))
    (outside loF) (outside (loF.trans inc)) loB (loB.trans inc.le)
    (fun p hp => ⟨covered p hp t,covered p hp u⟩)

theorem cofactor_profile_of_proper_divisor_bound {b u M : ℕ} (bp : 0<b) (up : 0<u)
    (small : ∀ {t : ℕ}, t ∣ u → t<u → b*t ≤ M) :
    (M^2<b*u → u=1 ∨ u.Prime) ∧ (1<u → b≤M) := by
  constructor
  · intro large
    by_contra! other
    obtain ⟨ne,composite⟩ := other
    let p := u.minFac
    let t := u/p
    have prime : p.Prime := Nat.minFac_prime ne
    have dv : p ∣ u := Nat.minFac_dvd _
    have eq : t*p=u := Nat.div_mul_cancel dv
    have pt : p ≤ t := Nat.minFac_le_div up composite
    have pbt := pt.trans (Nat.le_mul_of_pos_left t bp)
    have bt := small (Nat.div_dvd_of_dvd dv) (Nat.div_lt_self up prime.one_lt)
    have size : b*u ≤ (b*t)^2 := calc
      _ = b*(t*p) := congrArg (b*·) eq.symm
      _ = (b*t)*p := by ring
      _ ≤ (b*t)*(b*t) := Nat.mul_le_mul_left _ pbt
      _ = _ := (pow_two _).symm
    exact large.not_ge (size.trans (Nat.pow_le_pow_left bt 2))
  · intro bigger
    simpa only [Nat.mul_one] using small (one_dvd u) bigger

theorem radical_exponent_profile_of_pair_bound {c B s d u : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c (2^s*(d*u)) S) (hc : Odd c) (hB : 3≤B)
    (odd : Odd (d*u)) (cover : ∀ p ∈ c.primeFactors, p ∣ d)
    (bound : ∀ p r, PureSeedExample c (2^s*(d*u)) S p r → min p r ≤ B) :
    ((radicalIndexThreshold c B)^2 < 2^s*(d*u) → u=1 ∨ u.Prime) ∧
      (1<u → 2^s*d ≤ radicalIndexThreshold c B) := by
  let b := 2^s*d
  let M := radicalIndexThreshold c B
  have up := Nat.pos_of_mul_pos_left odd.pos
  have dp := Nat.pos_of_mul_pos_right odd.pos
  have bp : 0<b := Nat.mul_pos (by positivity) dp
  have small {t : ℕ} (hd : t ∣ u) (lt : t<u) : b*t ≤ M := by
    by_contra! large
    obtain ⟨q,r,ex,big⟩ := large_proper_cofactor_divisor_forces_pair D hc hB odd cover hd lt large
    exact big.not_ge (bound q r ex)
  simpa only [b,M,Nat.mul_assoc] using cofactor_profile_of_proper_divisor_bound bp up small

theorem registered_pure_bound_radical_exponents
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ M : ℕ, ∀ a S, SeedSupportData c a S → coreRadical c ∣ a →
      let d := coreRadical c
      let m := ordCompl[2] a
      (M^2<a → m=d ∨ ∃ p : ℕ, p.Prime ∧ m=d*p) ∧
      (m≠d → 2^(a.factorization 2)*d ≤ M) := by
  obtain ⟨b,hb⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  refine ⟨radicalIndexThreshold c B,?_⟩
  intro a S D divides
  let d := coreRadical c
  let m := ordCompl[2] a
  let s := a.factorization 2
  change (_ → m=d ∨ ∃ p : ℕ, p.Prime ∧ m=d*p) ∧ (m≠d → 2^s*d ≤ _)
  have ha : 0<a := by have := D.exponent; omega
  have om : Odd m := Nat.not_even_iff_odd.mp fun e =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp e)
  have od : Odd d := hc.of_dvd_nat (Nat.prod_primeFactors_dvd c)
  have canon : 2^s*m=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have dd : d ∣ m := ((Nat.coprime_two_right.mpr od).pow_right s).dvd_of_dvd_mul_left (canon ▸ divides)
  let u := m/d
  have mult : d*u=m := Nat.mul_div_cancel' dd
  have ae : 2^s*(d*u)=a := by rw [mult,canon]
  have cover (p : ℕ) (hp : p ∈ c.primeFactors) : p ∣ d := Finset.dvd_prod_of_mem id hp
  have pair (p r : ℕ) (w : PureSeedExample c (2^s*(d*u)) S p r) : min p r ≤ B :=
    (hb a S p r (ae ▸ w)).trans (le_max_right ..)
  have profile := radical_exponent_profile_of_pair_bound (ae ▸ D) hc (le_max_left ..)
    (mult ▸ om) cover pair
  constructor
  · intro large
    rcases profile.1 (ae ▸ large) with he | prime
    · left; simpa [he] using mult.symm
    · exact Or.inr ⟨u,prime,mult.symm⟩
  · intro diff
    apply profile.2
    have up : 0<u := Nat.pos_of_mul_pos_left (mult ▸ om.pos)
    by_contra! le
    have equ : u=1 := by omega
    exact diff (by simpa [equ] using mult.symm)

end Erdos1052.ForcedCore
