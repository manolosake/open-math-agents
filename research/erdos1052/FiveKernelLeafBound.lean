import research.erdos1052.FiveKernelCertificate
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Applying the finite profile to the five-power balance

This is the structural input to the remaining root-product estimate.
The parent-tree theorem master_gen is due to @adammcarter. The terminal-13
and large-source specialization follows @MacChan1203's desk note 222744.
-/

namespace Erdos1052.ForcedCore

theorem five_large_source_permitted_of_prime {p : ℕ} (prime : p.Prime)
    (cases : p=3 ∨ p%3=1 ∨ 5000≤p) : fiveLargeSourcePermitted p = true := by
  simp only [fiveLargeSourcePermitted,Bool.and_eq_true,decide_eq_true_eq]
  have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
    by_cases le : p≤d
    · exact Or.inl le
    · refine Or.inr fun div => ?_
      rcases (Nat.dvd_prime prime).mp div with one | eq <;> omega
  exact ⟨⟨⟨cases,permittedParent_of_prime prime prime.not_dvd_one (by simp)⟩,
    gate 41 (by decide)⟩,gate 43 (by decide)⟩

private theorem abundance_eq_one_add_inv {p : ℕ} (pos : 0<p) :
    abundance p = 1+1/(p:ℚ) := by
  unfold abundance
  rw [add_div,div_self (by exact_mod_cast pos.ne')]

theorem five_seeded_weighted_leaf_bound {seeded : Finset ℕ} {allowed : ℕ → Bool} {rows : List ParentWeight}
    (checked : seededProfileOK seeded allowed rows = true) {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (noShift : ∀ p ∈ P, ∀ r ∈ seeded, ¬r ∣ 1+p) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q := by
  let β (p : ℕ) := abundance p*profileWeight rows p
  have hB (p : ℕ) (hp : p ∈ P) :
      1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    have bounds := seededProfile_bounds checked p
    have p2 : 2<p := by have := (prime p hp).1.two_le; have := (prime p hp).2; omega
    have apos : 0≤abundance p := by unfold abundance; positivity
    constructor
    · rw [← abundance_eq_one_add_inv (prime p hp).1.pos]
      exact le_mul_of_one_le_right apos bounds.1
    · change abundance p*profileWeight rows p ≤ terminalFactor p
      rw [← charge_eq p2]
      exact mul_le_mul_of_nonneg_left bounds.2 apos
  have h4 (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ P) (div : r ∣ p+1) :
      (1+1/(r:ℚ))*β p ≤ β r := by
    have step := seededProfile_child checked (prime p hp).1 (prime p hp).2
      (prime r hr).1 (prime r hr).2 (by simpa [Nat.add_comm] using div)
      (permitted p hp) (fun h => noShift p hp r h (by simpa [Nat.add_comm] using div))
    have nonneg : 0≤abundance r := by unfold abundance; positivity
    have scaled := mul_le_mul_of_nonneg_left step nonneg
    simpa only [β,abundance_eq_one_add_inv (prime r hr).1.pos] using scaled
  obtain ⟨L,sub,leaves,bound⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.master_gen prime
      (fun c cp div => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_five).mp (cp.dvd_of_dvd_pow div))) (by positivity) balance β hB
      (fun p hp r hr div _ _ => h4 p hp r hr div)
  refine ⟨L,sub,?_,?_⟩
  · intro q hq c cp odd div
    exact Finset.mem_singleton.mp (leaves q hq c cp odd div)
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,β] using bound

theorem five_weighted_leaf_bound {allowed : ℕ → Bool} {rows : List ParentWeight}
    (checked : fiveProfileOK allowed rows = true) {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, allowed p = true)
    (no13 : ∀ p ∈ P, ¬13 ∣ 1+p) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight rows q :=
  five_seeded_weighted_leaf_bound (seeded := {13}) checked prime balance permitted
    (fun p hp _ hr => (Finset.mem_singleton.mp hr).symm ▸ no13 p hp)

theorem five_kernel_profile_leaf_bound {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (permitted : ∀ p ∈ P, fiveLargeSourcePermitted p = true)
    (no13 : ∀ p ∈ P, ¬13 ∣ 1+p) :
    ∃ L : Finset ℕ, L ⊆ P ∧
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c=5) ∧
      (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((1+(5:ℚ)^e)/(5:ℚ)^e)*
        ∏ q ∈ L, abundance q*profileWeight fiveLargeSourceRows q :=
  five_weighted_leaf_bound five_large_source_profile_checked prime balance permitted no13

end Erdos1052.ForcedCore
