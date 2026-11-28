import research.erdos1052.ForestEighteen
import research.erdos1052.WindowCoreNine
import research.erdos1052.WindowCases0
import research.erdos1052.WindowCases1
import research.erdos1052.WindowCases2
import research.erdos1052.WindowCases3

/-!
# A 690-core exclusion and a classified candidate

Among the 767 odd powerful cores through one million, 690 cannot complete
the unitary balance. For core 9 the sole completion gives 90, recovering
Jennifer DeBoer's 1993 theorem. A further completion therefore requires
one of 76 other cores. The original closure census is due to @edzhuang.
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

private def newRows := windowRows0 ++ windowRows1 ++ windowRows2 ++ windowRows3

private theorem newRows_valid : newRows.all WindowRecord.valid = true := by
  simp [newRows, windowRows0_valid, windowRows1_valid, windowRows2_valid, windowRows3_valid]

def windowExtra : List ℕ := newRows.map WindowRecord.core

theorem windowExtra_count : windowExtra.length = 28 := by decide +kernel

theorem windowExtra_nodup : windowExtra.Nodup := by
  have h : windowExtra.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).imp fun ht => Nat.ne_of_lt ht

theorem windowExtra_subset {c : ℕ} (h : c ∈ windowExtra) : c ∈ forestRemaining := by
  have hr : windowExtra.all (fun n => forestRemaining.contains n) = true := by decide +kernel
  simpa using List.all_eq_true.mp hr c h

theorem windowExtra_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ windowExtra)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  intro hb
  have h9 : 9 ∉ windowExtra := by decide +kernel
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  have ho : ∀ q ∈ S, q ≠ 2 := by
    rintro q hq rfl
    exact (hS 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have h := t.classify (List.all_eq_true.mp newRows_valid t ht) (completion_of_balance ha hc hS hb) ha hc ho
  exact h9 (h.2.1 ▸ List.mem_map.mpr ⟨t,ht,rfl⟩)

def windowExcluded := excludedWithForest ++ windowExtra

def windowRemaining := forestRemaining.filter fun c => !(windowExtra.contains c)

def windowOther := windowRemaining.filter fun c => c != 9

theorem windowExcluded_count : windowExcluded.length = 690 := by
  rw [windowExcluded, List.length_append, excludedWithForest_count, windowExtra_count]

theorem windowRemaining_count : windowRemaining.length = 77 := by decide +kernel

theorem windowOther_count : windowOther.length = 76 := by decide +kernel

theorem windowRemaining_nodup : windowRemaining.Nodup := forestRemaining_nodup.filter _

theorem windowOther_nodup : windowOther.Nodup := windowRemaining_nodup.filter _

theorem windowExcluded_nodup : windowExcluded.Nodup := by
  refine List.nodup_append.mpr ⟨excludedWithForest_nodup, windowExtra_nodup, ?_⟩
  intro x hx y hy
  exact (List.nodup_append.mp forest_census_nodup).2.2 x hx y (windowExtra_subset hy)

private theorem window_remaining_iff {c : ℕ} :
    c ∈ windowRemaining ↔ c ∈ forestRemaining ∧ c ∉ windowExtra := by simp [windowRemaining]

theorem windowCensus_nodup : (windowExcluded ++ windowRemaining).Nodup := by
  refine List.nodup_append.mpr ⟨windowExcluded_nodup, windowRemaining_nodup, ?_⟩
  rintro x hx y hy rfl
  obtain ⟨hr, he⟩ := window_remaining_iff.mp hy
  rcases List.mem_append.mp hx with ho | hn
  · exact (List.nodup_append.mp forest_census_nodup).2.2 x ho x hr rfl
  · exact he hn

theorem mem_windowCensus_iff {c : ℕ} :
    c ∈ windowExcluded ++ windowRemaining ↔ Odd c ∧ c ≤ 1000000 ∧ Powerful c := by
  rw [← mem_forest_census_iff, List.mem_append, List.mem_append, windowExcluded,
    List.mem_append, window_remaining_iff]
  constructor
  · rintro ((h | h) | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr (windowExtra_subset h)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases he : c ∈ windowExtra
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨h,he⟩

theorem windowExcluded_no_balance {a c : ℕ} {S : Finset ℕ} (hm : c ∈ windowExcluded)
    (ha : 0 < a) (hc : Odd c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c) :
    sigma (2^a*c)*shifts S ≠ 2*(2^a*c)*supportProd S := by
  rcases List.mem_append.mp hm with ho | hn
  · exact excludedWithForest_no_balance ho ha hc hS
  · exact windowExtra_no_balance hn ha hc hS

/-- All completions with core at most one million either give the classical
number 90 or have a core in the explicit list of 76 other possibilities. -/
theorem window_classification {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hcap : c ≤ 1000000) (hp : Powerful c) (hS : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hb : sigma (2^a*c)*shifts S = 2*(2^a*c)*supportProd S) :
    (c=9 ∧ a=1 ∧ S={5} ∧ 2^a*c*supportProd S=90) ∨ c ∈ windowOther := by
  by_cases hn : c=9
  · subst c
    obtain ⟨ha', hS'⟩ := (coreNine_balance_iff ha hS).mp hb
    exact Or.inl ⟨rfl, ha', hS', coreNine_value ha hS hb⟩
  · have hm : c ∈ windowRemaining := window_remaining_iff.mpr
      ⟨forestRemaining_of_balance ha hc hcap hp hS hb, fun h => windowExtra_no_balance h ha hc hS hb⟩
    exact Or.inr (List.mem_filter.mpr ⟨hm, by simpa using hn⟩)

end Erdos1052.ForcedCore
