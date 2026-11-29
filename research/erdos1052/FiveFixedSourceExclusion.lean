import research.erdos1052.FiveKernelRootProduct
import research.erdos1052.FiveSupplierFiftyNine

/-!
# A profile forcing 37 when the unique supplier of 3 is 59

The profile changes just three caps in the original terminal-13 certificate.
The unique supplier at 3 is 59. With 37 absent the first permitted supplier
at 19 is at least 151, and the first possible parent of 59 is at least 235.
-/

namespace Erdos1052.ForcedCore

def fiveFixed59Permitted (p : ℕ) : Bool :=
  decide (p ≠ 37) && (decide (p=59) ||
    (decide (p=3 ∨ p%3=1) && fiveLargeSourcePermitted p))

def fiveFixed59Rows : List ParentWeight :=
  [⟨3,20,(60/59 : ℚ)*(118/117)⟩,⟨19,3,(76/75 : ℚ)⟩,⟨59,1,(118/117 : ℚ)⟩] ++
    fiveLargeSourceRows.filter (fun row => row.prime != 3 && row.prime != 19 && row.prime != 59)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_fixed59_profile_checked : fiveProfileOK fiveFixed59Permitted fiveFixed59Rows = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem five_fixed59_numeric_gap :
    (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight fiveFixed59Rows 3)*
      fiveProfileRootRectangle fiveFixed59Rows/(1-fiveRootTailLoss)) < 2 := by
  decide +kernel

theorem five_filtered_seeded_profile_balance_impossible {seeded : Finset ℕ} {allowed keep : ℕ → Bool} {rows : List ParentWeight}
    (checked : seededProfileOK seeded allowed rows = true)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
      fiveFilteredRootRectangle keep rows/(1-fiveRootTailLoss)) < 2)
    {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (kept : ∀ p ∈ P, keep p = true)
    (noShift : ∀ p ∈ P, ∀ r ∈ seeded, ¬r ∣ 1+p) : False := by
  obtain ⟨L,sub,leaves,lower⟩ := five_seeded_weighted_leaf_bound checked prime balance permitted noShift
  have upper := five_filtered_seeded_root_product_bound checked L (fun p hp => prime p (sub hp))
    (fun p hp => kept p (sub hp)) leaves
  have weight_pos : 0 ≤ ∏ q ∈ L, abundance q*profileWeight rows q :=
    Finset.prod_nonneg fun p _ => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (seededProfile_bounds checked p).1)
  have seed5 : (1+(5:ℚ)^e)/(5:ℚ)^e = 1+1/(5:ℚ)^e := by
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed5] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j ≤ 1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have inequality : (2:ℚ) < 2 := calc
    (2:ℚ) ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, abundance q*profileWeight rows q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) a_min)
        (coeff 5 (by norm_num) e_min) (by positivity) (by positivity)) weight_pos
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < _ := gap
  exact lt_irrefl _ inequality

theorem five_seeded_profile_balance_impossible {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List ParentWeight}
    (checked : seededProfileOK seeded allowed rows = true)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
      fiveProfileRootRectangle rows/(1-fiveRootTailLoss)) < 2)
    {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (noShift : ∀ p ∈ P, ∀ r ∈ seeded, ¬r ∣ 1+p) : False := by
  apply five_filtered_seeded_profile_balance_impossible (keep := fun _ => true) checked _
    a_min e_min prime balance permitted (fun _ _ => rfl) noShift
  simpa only [fiveFilteredRootRectangle, fiveFilteredRootFactor, if_true, fiveProfileRootRectangle]
    using gap

theorem five_profile_balance_impossible {allowed : ℕ → Bool} {rows : List ParentWeight}
    (checked : fiveProfileOK allowed rows = true)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*((abundance 3*profileWeight rows 3)*
      fiveProfileRootRectangle rows/(1-fiveRootTailLoss)) < 2)
    {a e : ℕ} {P : Finset ℕ} (a_min : 20≤a) (e_min : 41≤e)
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (no13 : ∀ p ∈ P, ¬13 ∣ 1+p) : False :=
  five_seeded_profile_balance_impossible (seeded := {13}) checked gap a_min e_min prime balance permitted
    (fun p hp _ hr => (Finset.mem_singleton.mp hr).symm ▸ no13 p hp)

theorem five_terminal_supplier59_requires37 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (terminal : e%4=2)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) : 37 ∈ P := by
  by_contra absent
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  have d13 : 13 ∣ 1+5^e := (show 13 ∣ 1+5^2 by decide).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (e0:=2) terminal)
  have noShift := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime hK balance).2.2.2.2.2.2.2
  apply five_profile_balance_impossible five_fixed59_profile_checked five_fixed59_numeric_gap
    a_min e_min prime balance _ (fun p hp => by
      simpa only [Nat.add_comm 1 p] using noShift 13 (by decide) (by decide) (by decide) d13 p hp)
  intro p hp
  have p37 : p ≠ 37 := fun eq => absent (eq ▸ hp)
  simp only [fiveFixed59Permitted,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨p37,?_⟩
  by_cases p59 : p=59
  · exact Or.inl p59
  have pp := (prime p hp).1
  have cases : p=3 ∨ p%3=1 := by
    by_cases p3 : p=3
    · exact Or.inl p3
    have nzmod : p%3 ≠ 0 := fun h => p3
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have no3 : ¬3 ∣ p+1 := fun h => p59 (only p hp h)
    exact Or.inr (by omega)
  exact Or.inr ⟨cases,five_large_source_permitted_of_prime pp (cases.imp_right Or.inl)⟩

theorem five_terminal_supplier59_large_parent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (even_a : Even a) (terminal : e%4=2)
    (mem : 59 ∈ P) (only : ∀ p ∈ P, 3 ∣ p+1 → p=59) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=59*k ∧ k%6=4 ∧ 8731≤p := by
  have forced := five_terminal_supplier59_requires37 prime balance a_min e_min terminal only
  obtain ⟨p,hp,k,hk,cong,cases⟩ := five_terminal_supplier59_gap prime balance even_a terminal mem only
  refine ⟨p,hp,k,hk,cong,?_⟩
  exact cases.resolve_left (fun h => h.2.2 forced)

end Erdos1052.ForcedCore
