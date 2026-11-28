import research.erdos1052.MersenneProductTail

/-!
# A checkable fixed-core forest obstruction

A forced subset first reduces the balance to a ratio C/2^b. Four small
Mersenne primes and a universal tail bound control the remaining abundancy.
A strict rational comparison rules out every exponent from five onward.
Additional direct seed traces check exponents one through four.
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
    (∏ q ∈ T, abundance q)*(supportProd T : ℚ) = (shifts T : ℚ) := by
  unfold supportProd shifts
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
  unfold abundance
  field_simp
  ring

theorem residual_gap_false {a b C L : ℕ} {T : Finset ℕ} {U : ℚ} (hC : 0 < C)
    (pos : ∀ q ∈ T, 0 < q) (hlo : (L:ℚ) ≤ 2^a)
    (hpu : (∏ q ∈ T, abundance q) ≤ U)
    (eqn : (2^a+1)*2^b*shifts T = 2^a*C*supportProd T)
    (gap : ((L:ℚ)+1)*2^b*U < L*(C:ℚ)) : False := by
  let P := ∏ q ∈ T, abundance q
  have hnat : 0 < supportProd T := Finset.prod_pos fun q hq => pos q hq
  have hpos : 0 < (supportProd T : ℚ) := by exact_mod_cast hnat
  have he : ((2:ℚ)^a+1)*2^b*(shifts T : ℚ) = 2^a*(C:ℚ)*(supportProd T:ℚ) := by
    exact_mod_cast eqn
  have hquot : ((2:ℚ)^a+1)*2^b*P = 2^a*(C:ℚ) := by
    apply mul_right_cancel₀ hpos.ne'
    rw [mul_assoc, abundance_times_support (fun q h => pos q h)]
    exact he
  let V := (2:ℚ)^b*U
  have hg : (L+1)*V < L*(C:ℚ) := by simpa only [V, mul_assoc] using gap
  have hcp : (0:ℚ)<C := by exact_mod_cast hC
  have hCV : 0 ≤ (C:ℚ)-V := by
    by_contra! h
    have hL : (0:ℚ) ≤ L := by positivity
    nlinarith [mul_nonneg hL (show 0 ≤ V-(C:ℚ) by linarith)]
  have hbound : (2:ℚ)^a*C ≤ (2^a+1)*V := by
    rw [← hquot]
    simpa only [V, mul_assoc] using
      mul_le_mul_of_nonneg_left hpu (show (0:ℚ) ≤ (2^a+1)*2^b by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) hCV]

private theorem gap_impossible {a b C : ℕ} {T A : Finset ℕ} (hC : 0 < C) (ha : 5 ≤ a)
    (pr : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (hA : ∀ q ∈ A, 2 ≤ q)
    (cover : ∀ q ∈ T, q ∈ smallMersennes → q ∈ A)
    (eqn : (2^a+1)*2^b*shifts T = 2^a*C*supportProd T)
    (gap : 33 * (2:ℚ)^b * (factorWeight C * (256/255) * ∏ q ∈ A, terminalFactor q) <
       32*(C:ℚ)) : False := by
  let P := ∏ q ∈ T, abundance q
  let U := factorWeight C * (256/255 : ℚ) * ∏ q ∈ A, terminalFactor q
  have hd : shifts T ∣ 2^a*C*supportProd T := eqn ▸ dvd_mul_left _ _
  have hf := residual_product_majorant hC.ne' pr hd
  have ht := terminal_product_bound (fun q h => (pr q h).1) hA cover
  have hpu : P ≤ U := hf.trans (by
    dsimp [U]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (zero_le_one.trans (factorWeight_ge_one C)))
  apply residual_gap_false (L := 32) hC (fun q h => (pr q h).1.pos) ?_ hpu eqn (by convert gap using 1 <;> norm_num [U])
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ha : 32 ≤ 2^a)

structure ForestCertificate where
  core : ℕ
  factors : List ℕ
  forced : List ℕ
  spareFactors : List ℕ
  twos : ℕ
  shortTraces : List (List ℕ × ℕ)
deriving Repr

def ForestCertificate.listSigma (t : ForestCertificate) : ℕ :=
  ∏ p ∈ t.factors.toFinset, (1 + p ^ t.factors.count p)

def ForestCertificate.available (t : ForestCertificate) : Finset ℕ :=
  smallMersennes.filter fun p => ¬p ∣ t.core ∧ p ∉ t.forced.toFinset

def ForestCertificate.largeOK (t : ForestCertificate) : Bool :=
  grow t.core t.listSigma ∅ t.forced &&
    decide (0 < t.spareFactors.prod ∧
      2^t.twos*(2*t.core*supportProd t.forced.toFinset) =
        t.spareFactors.prod*(t.listSigma*shifts t.forced.toFinset) ∧
      33*(2:ℚ)^t.twos * ((t.spareFactors.map potential).prod * (256/255 : ℚ) *
          ∏ p ∈ t.available, terminalFactor p) < 32*(t.spareFactors.prod:ℚ))

def ForestCertificate.shortOK (t : ForestCertificate) (a : ℕ) : Bool :=
  let w := t.shortTraces[a-1]?.getD ([], 0)
  decide (w.2 ≠ 0) &&
    check t.core ((2^a+1)*t.listSigma) (t.factors.count w.2) ∅ w.1 w.2

def ForestCertificate.valid (t : ForestCertificate) : Bool :=
  t.factors.all trialPrime && decide (t.factors.prod = t.core) &&
    t.spareFactors.all trialPrime && t.largeOK &&
      (List.range 4).all (fun i => t.shortOK (i+1))

theorem ForestCertificate.no_completion {a : ℕ} {S : Finset ℕ} (t : ForestCertificate)
    (hv : t.valid = true) (H : Completion a t.core S) (ha : 0 < a)
    (hodd : ∀ q ∈ S, q ≠ 2) : False := by
  simp only [ForestCertificate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hfs, hprod⟩, hsp⟩, hlarge⟩, hshort⟩ := hv
  have he : sigma t.core = t.listSigma := sigma_from_factors t.factors hprod hfs
  by_cases h5 : 5 ≤ a
  · simp only [ForestCertificate.largeOK, Bool.and_eq_true, decide_eq_true_eq] at hlarge
    obtain ⟨hgrow, hC, heqn, hgap⟩ := hlarge
    let D := t.forced.toFinset
    let T := S \ D
    have hD : D ⊆ S := grow_sound H (one_dvd (2^a+1)) (Finset.empty_subset _)
      (by simpa [he] using hgrow)
    have sub : T ⊆ S := Finset.sdiff_subset
    have hx := strip_forced_balance H hD (by simpa only [he] using heqn)
    have hw : factorWeight t.spareFactors.prod = (t.spareFactors.map potential).prod := by
      have perm := Nat.primeFactorsList_unique rfl
        (fun p hp => trialPrime_sound (List.all_eq_true.mp hsp p hp))
      exact (perm.symm.map potential).prod_eq
    apply gap_impossible (T := T) (A := t.available) hC h5
      (fun q h => ⟨(H.primes q (sub h)).1, hodd q (sub h)⟩) ?_ ?_ hx
      (by simpa [hw] using hgap)
    · intro q h
      have hsmall := (Finset.mem_filter.mp h).1
      simp [smallMersennes] at hsmall
      omega
    · intro q hq hs
      exact Finset.mem_filter.mpr ⟨hs, (H.primes q (sub hq)).2, (Finset.mem_sdiff.mp hq).2⟩
  · have h := List.all_eq_true.mp hshort (a-1) (List.mem_range.mpr (by omega))
    rw [show a-1+1=a by omega] at h
    simp only [ForestCertificate.shortOK, Bool.and_eq_true, decide_eq_true_eq] at h
    let w := t.shortTraces[a-1]?.getD ([], 0)
    have perm := Nat.primeFactorsList_unique hprod (fun p hp =>
      trialPrime_sound (List.all_eq_true.mp hfs p hp))
    have hv : t.factors.count w.2 = t.core.factorization w.2 := by
      rw [← Nat.primeFactorsList_count_eq]
      exact perm.count_eq _
    apply check_seed_sound H (dvd_refl (2^a+1)) (p := w.2) (trace := w.1) h.1 (Finset.empty_subset _)
    simpa only [he, ← hv] using h.2

end Erdos1052.ForcedCore
