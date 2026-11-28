import research.erdos1052.ExceptionalResidual
import research.erdos1052.ReciprocalForest

/-!
# No balanced completion for a ≡ 32 mod 64 and odd powerful core ≤ 10¹²

Remove each candidate core's forced primes and use the common residual
balance. Odd children of the remaining shifts belong to the free support
or equal 349. Squarefreeness ensures different parents have different
children. The reciprocal bound then makes the residual product too small.

The fixed-core closure computations were proposed by @edzhuang. This
proof uses @Progren's factored balance, the shift-forest viewpoint discussed
with @sobrien032, and the Mersenne-chain method of S. W. Graham (1989).
-/

namespace Erdos1052.ForcedCore

open scoped BigOperators
set_option maxHeartbeats 1200000

private theorem val_of_simple_support {R : Finset ℕ} (hR : ∀ q ∈ R, Nat.Prime q)
    (a : ℕ) {p : ℕ} (h2 : p ≠ 2) :
    (2^a * supportProd R).factorization p = if p ∈ R then 1 else 0 := by
  have hn : supportProd R ≠ 0 := (Finset.prod_pos fun q hq => (hR q hq).pos).ne'
  have hprod : (supportProd R).factorization p = if p ∈ R then 1 else 0 := by
    unfold supportProd
    rw [Nat.factorization_prod_apply (fun q hq => (hR q hq).ne_zero)]
    calc
      ∑ q ∈ R, q.factorization p = ∑ q ∈ R, (if q = p then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(hR q hq).factorization, Finsupp.single_apply]
      _ = _ := by simp
  rw [Nat.factorization_mul (by positivity) hn]
  simp [Finsupp.add_apply, Nat.prime_two.factorization_pow, Ne.symm h2, hprod]

private theorem odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q := by
  let b := ordCompl[2] (1+q)
  have hb : b ≠ 1 := by
    intro hx
    apply hnot
    refine ⟨(1+q).factorization 2, ?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^((1+q).factorization 2) * b = 1+q at h
    simpa [hx] using h.symm
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
  refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

private theorem child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
    (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q := by
  obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
  have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
  obtain ⟨k,hk⟩ := hdiv
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp only [mul_one] at hk
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
    exact hp h.symm
  rw [hk]
  exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

private theorem residual_shift_bound {a : ℕ} {T : Finset ℕ} (H : Residual a T) :
    3 * shifts T ≤ 4 * supportProd T := by
  classical
  let R := insert 349 T
  have hR (p : ℕ) (hp : p ∈ R) : Nat.Prime p := by
    rcases Finset.mem_insert.mp hp with rfl | hin
    · norm_num
    · exact (H.primes p hin).1
  have hpos : 0 < supportProd R := Finset.prod_pos fun p hp => (hR p hp).pos
  have hn : 2^a * supportProd R ≠ 0 := by positivity
  let L := T.filter (fun q => ∃ k : ℕ, 1+q = 2^k)
  let U := T \ L
  have hx (q : ℕ) (hq : q ∈ U) : ∃ p, p ∈ R ∧ Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q ∧ 2*p ≤ 1+q := by
    obtain ⟨ht, hL⟩ := Finset.mem_sdiff.mp hq
    have hnot : ¬∃ k : ℕ, 1+q = 2^k := fun h => hL (Finset.mem_filter.mpr ⟨ht,h⟩)
    obtain ⟨p, pp, h2, hdiv⟩ := odd_factor_of_shift hnot
    have hshift : 1+q ∣ shifts T := Finset.dvd_prod_of_mem _ ht
    have hv := pp.factorization_pos_of_dvd hn (hdiv.trans (hshift.trans H.shift_dvd))
    rw [val_of_simple_support hR a h2] at hv
    have hin : p ∈ R := by split at hv <;> simp_all
    exact ⟨p, hin, pp, h2, hdiv, child_size (H.primes q ht).1 (H.primes q ht).2 pp h2 hdiv⟩
  let f (q : ℕ) := if h : q ∈ U then Classical.choose (hx q h) else 0
  have fp (q : ℕ) (hq : q ∈ U) :
      f q ∈ R ∧ Nat.Prime (f q) ∧ f q ≠ 2 ∧ f q ∣ 1+q ∧ 2*f q ≤ 1+q := by
    simpa [f,hq] using Classical.choose_spec (hx q hq)
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro q hq r hr he
    by_contra hne
    have sub : ({q,r} : Finset ℕ) ⊆ T := by
      intro x h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact (Finset.mem_sdiff.mp hq).1
      · exact (Finset.mem_sdiff.mp hr).1
    have hpr := fp q hq
    have hdr : f q ∣ 1+r := he ▸ (fp r hr).2.2.2.1
    have hsq : (f q)^2 ∣ shifts T := by
      have hpair := Finset.prod_dvd_prod_of_subset {q,r} T (fun x => 1+x) sub
      rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton] at hpair
      exact (by simpa [pow_two] using Nat.mul_dvd_mul hpr.2.2.2.1 hdr :
        (f q)^2 ∣ (1+q)*(1+r)).trans hpair
    have hv := (hpr.2.1.pow_dvd_iff_le_factorization hn).mp (hsq.trans H.shift_dvd)
    rw [val_of_simple_support hR a hpr.2.2.1] at hv
    split at hv <;> omega
  apply shifts_le_four_thirds (fun q h => (H.primes q h).1.pos)
  exact forest_reciprocals (Finset.filter_subset _ _) (fun q h => (H.primes q h).1)
    H.no_three H.no_seven H.no_anchor (fun _ h => (Finset.mem_filter.mp h).2) f
    (fun q h => ⟨(fp q h).1, (fp q h).2.2.2.2⟩) inj

theorem residual_impossible {a : ℕ} {T : Finset ℕ} (ha : 6 ≤ a) (H : Residual a T) : False := by
  have hsup : 0 < supportProd T := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  have hpow : 64 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hs := residual_shift_bound H
  have hle : (3*(2^a*(349*fermatSeed 5)))*supportProd T ≤ (4*((2^a+1)*2^40))*supportProd T := by
    calc
      _ = 3*((2^a+1)*2^40*shifts T) := by rw [H.balance]; ring
      _ = ((2^a+1)*2^40)*(3*shifts T) := by ring
      _ ≤ ((2^a+1)*2^40)*(4*supportProd T) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_right hle hsup
  norm_num [fermatSeed] at h
  omega

theorem no_balance_through_trillion {a c : ℕ} {S : Finset ℕ}
    (ha : a % 64 = 32) (hc : Odd c) (hp : Powerful c) (hcap : c ≤ 1000000000000)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*c) :
    sigma (2^a*c) * shifts S ≠ 2*(2^a*c)*supportProd S := by
  intro hb
  have hap : 0 < a := by omega
  have H := completion_of_balance hap hc hS hb
  have oddS (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
    rintro rfl
    exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 hap.ne') c)
  have hcases := trillion_cases_of_mod H hc hp hcap ha
  obtain ⟨T, hT⟩ := exceptional_residual H oddS ha hcases
  exact residual_impossible (by omega) hT

end Erdos1052.ForcedCore
