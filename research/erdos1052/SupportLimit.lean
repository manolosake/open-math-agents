import research.erdos1052.UniformAbundancy
import Mathlib.Topology.Sequences

/-!
# Pointwise limits of simple-prime supports

Every sequence of finite supports has a subsequence with stable membership
at each natural number. Finite-prime restrictions of a balanced completion
therefore pass to the limiting set.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def SupportStabilizes (S : ℕ → Finset ℕ) (L : Set ℕ) : Prop :=
  ∀ p, ∀ᶠ n in atTop, p ∈ S n ↔ p ∈ L

theorem exists_stable_subsequence (S : ℕ → Finset ℕ) :
    ∃ (L : Set ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ SupportStabilizes (S ∘ φ) L := by
  let x (n p : ℕ) : Bool := decide (p ∈ S n)
  obtain ⟨l,φ,hφ,h⟩ := CompactSpace.tendsto_subseq x
  refine ⟨{p | l p = true},φ,hφ,?_⟩
  intro p
  have hp := tendsto_pi_nhds.mp h p
  rw [nhds_discrete Bool, tendsto_pure] at hp
  filter_upwards [hp] with n hn
  change decide (p ∈ S (φ n)) = l p at hn
  change p ∈ S (φ n) ↔ l p = true
  rw [← hn]
  simp

theorem stable_finite_membership {S : ℕ → Finset ℕ} {L : Set ℕ}
    (h : SupportStabilizes S L) (D : Finset ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ D, p ∈ S n ↔ p ∈ L :=
  (eventually_all_finset D).mpr fun p _ => h p

theorem stable_finite_subset {S : ℕ → Finset ℕ} {L : Set ℕ}
    (h : SupportStabilizes S L) {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) :
    ∀ᶠ n in atTop, D ⊆ S n := by
  filter_upwards [stable_finite_membership h D] with n hn
  exact fun p hp => (hn p hp).mpr (hD hp)

noncomputable def supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ := by
  classical exact (Finset.range (2^K)).filter (· ∈ L)

theorem stable_prefix {S : ℕ → Finset ℕ} {L : Set ℕ} (h : SupportStabilizes S L) (K : ℕ) :
    ∀ᶠ n in atTop, (S n).filter (· < 2^K) = supportPrefix L K := by
  classical
  filter_upwards [stable_finite_membership h (Finset.range (2^K))] with n hn
  ext p
  by_cases hp : p < 2^K
  · simp [supportPrefix,hp,hn p (Finset.mem_range.mpr hp)]
  · simp [supportPrefix,hp]

theorem stable_strict_ratio {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : SupportStabilizes S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) :
    sigma c * shifts D < 2*c*supportProd D := by
  obtain ⟨n, hn⟩ := (stable_finite_subset h hD).exists
  exact strict_ratio (H n) hn

theorem stable_forced_prime {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (h : SupportStabilizes S L) {D : Finset ℕ}
    (hD : (D : Set ℕ) ⊆ L) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hc : ¬p ∣ c)
    (hd : p ∣ sigma c * shifts D) : p ∈ L := by
  obtain ⟨n,hn,hm⟩ := ((stable_finite_subset h hD).and (h p)).exists
  exact hm.mp (forced_prime (H n) hn hp ho hc hd)

theorem stable_odd_capacity {a : ℕ → ℕ} {c : ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    [DecidablePred (· ∈ L)] (H : ∀ n, Completion (a n) c (S n)) (h : SupportStabilizes S L)
    {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ L) {p : ℕ} (ho : p ≠ 2) :
    (sigma c * shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0 := by
  obtain ⟨n,hn,hm⟩ := ((stable_finite_subset h hD).and (h p)).exists
  have hc := (H n).core_pos
  have hs : 0 < supportProd (S n) := Finset.prod_pos fun q hq => ((H n).primes q hq).1.pos
  have hp : sigma c * shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hv := (Nat.factorization_le_iff_dvd hp (by positivity)).mpr (forcedProduct_dvd (H n) hn)
  simpa only [odd_valuation (H n) ho, hm] using hv p

end Erdos1052.ForcedCore
