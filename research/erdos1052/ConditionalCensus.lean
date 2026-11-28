import research.erdos1052.WindowCensus
import research.erdos1052.ConditionalCases0
import research.erdos1052.ConditionalCases1
import research.erdos1052.ConditionalCases2
import research.erdos1052.ConditionalCases3
import research.erdos1052.ConditionalCases4
import research.erdos1052.ConditionalCases5

/-!
# Uniform exclusion of 720 of the 767 odd powerful cores up to one million

Thirty further cores are ruled out by branching on membership of small primes
in the free support. Each terminal branch has a checked certificate, for
every exponent a≥8. The seven smaller positive exponents are checked directly.
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

private def conditionalProofs := conditionalRows0 ++ conditionalRows1 ++ conditionalRows2 ++ conditionalRows3 ++ conditionalRows4 ++ conditionalRows5

private theorem conditionalProofs_valid : conditionalProofs.all ConditionalRecord.valid = true := by
  simp [conditionalProofs, conditionalRows0_valid, conditionalRows1_valid, conditionalRows2_valid, conditionalRows3_valid, conditionalRows4_valid, conditionalRows5_valid]

def conditionalExtra : List ℕ := conditionalProofs.map ConditionalRecord.core

theorem conditionalExtra_count : conditionalExtra.length = 30 := by decide +kernel

theorem conditionalExtra_nodup : conditionalExtra.Nodup := by
  have h : conditionalExtra.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).imp fun ht => Nat.ne_of_lt ht

theorem conditionalExtra_subset {c : ℕ} (h : c ∈ conditionalExtra) : c ∈ windowRemaining := by
  have hr : conditionalExtra.all (fun n => windowRemaining.contains n) = true := by decide +kernel
  simpa using List.all_eq_true.mp hr c h

theorem conditionalExtra_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ conditionalExtra)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  intro hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  have ho : ∀ q ∈ S, q ≠ 2 := by
    rintro q hq rfl
    exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  exact t.no_completion (List.all_eq_true.mp conditionalProofs_valid t ht)
    (completion_of_balance ha hc hS hb) ha hc ho

def conditionalExcluded := windowExcluded ++ conditionalExtra

def conditionalRemaining := windowRemaining.filter fun c => !(conditionalExtra.contains c)

def conditionalOther := conditionalRemaining.filter fun c => c != 9

theorem conditionalExcluded_count : conditionalExcluded.length = 720 := by
  rw [conditionalExcluded, List.length_append, windowExcluded_count, conditionalExtra_count]

theorem conditionalRemaining_count : conditionalRemaining.length = 47 := by decide +kernel

theorem conditionalOther_count : conditionalOther.length = 46 := by decide +kernel

theorem conditionalRemaining_nodup : conditionalRemaining.Nodup := windowRemaining_nodup.filter _

theorem conditionalOther_nodup : conditionalOther.Nodup := conditionalRemaining_nodup.filter _

theorem conditionalExcluded_nodup : conditionalExcluded.Nodup := by
  refine List.nodup_append.mpr ⟨windowExcluded_nodup, conditionalExtra_nodup, ?_⟩
  intro x hx y hy
  exact (List.nodup_append.mp windowCensus_nodup).2.2 x hx y (conditionalExtra_subset hy)

private theorem conditional_remaining_iff {c : ℕ} :
    c ∈ conditionalRemaining ↔ c ∈ windowRemaining ∧ c ∉ conditionalExtra := by simp [conditionalRemaining]

theorem conditionalCensus_nodup : (conditionalExcluded ++ conditionalRemaining).Nodup := by
  refine List.nodup_append.mpr ⟨conditionalExcluded_nodup, conditionalRemaining_nodup, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨hr, he⟩ := conditional_remaining_iff.mp hy
  rcases List.mem_append.mp hx with ho | hn
  · exact (List.nodup_append.mp windowCensus_nodup).2.2 x ho x hr rfl
  · exact he hn

theorem mem_conditionalCensus_iff {c : ℕ} :
    c ∈ conditionalExcluded ++ conditionalRemaining ↔ Odd c ∧ c ≤ 1000000 ∧ Powerful c := by
  rw [← mem_windowCensus_iff, List.mem_append, List.mem_append, conditionalExcluded,
    List.mem_append, conditional_remaining_iff]
  constructor
  · rintro ((h | h) | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr (conditionalExtra_subset h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases he : c ∈ conditionalExtra
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨h,he⟩

theorem conditionalExcluded_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ conditionalExcluded)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  rcases List.mem_append.mp hm with ho | hn
  · exact windowExcluded_no_balance ho ha hc hS
  · exact conditionalExtra_no_balance hn ha hc hS

/-- All completions with core at most one million either give the classical
number 90 or have a core in the explicit list of 46 other possibilities. -/
theorem conditional_classification {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hcap : c ≤ 1000000) (hp : Powerful c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hb : sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S) :
    (c=9 ∧ a=1 ∧ S={5} ∧ 2^a*c*supportProd S=90) ∨ c ∈ conditionalOther := by
  by_cases hn : c=9
  · subst c
    obtain ⟨ha', hS'⟩ := (coreNine_balance_iff ha hS).mp hb
    exact Or.inl ⟨rfl, ha', hS', coreNine_value ha hS hb⟩
  · have hr : c ∈ windowRemaining := by
      rcases List.mem_append.mp (mem_windowCensus_iff.mpr ⟨hc,hcap,hp⟩) with he | hr
      · exact (windowExcluded_no_balance he ha hc hS hb).elim
      · exact hr
    have hm : c ∈ conditionalRemaining := conditional_remaining_iff.mpr
      ⟨hr, fun h => conditionalExtra_no_balance h ha hc hS hb⟩
    exact Or.inr (List.mem_filter.mpr ⟨hm, by simpa using hn⟩)

end Erdos1052.ForcedCore
