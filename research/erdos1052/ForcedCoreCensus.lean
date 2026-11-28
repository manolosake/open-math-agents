import research.erdos1052.ForcedCoreTable
import research.erdos1052.PowerfulCensus

/-!
# Of the 767 odd powerful cores up to one million, only 123 remain candidates

The computational discovery is @edzhuang's (Left to Solve note 196941).
The following exact partition, the full census and the impossibility of all
644 certified cases for arbitrary positive exponent are kernel-checked.
Membership in the remaining list is a necessary condition for balance.
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Cores in the finite census left undecided by the forced-prime test. -/
def remaining : List ℕ :=
  [1, 9, 25, 27, 81, 121, 225, 243, 343, 625,
   1089, 1125, 1225, 2187, 2197, 2401, 3025, 3087, 3267, 4563,
   5625, 6075, 7225, 8575, 9261, 9801, 13689, 14641, 16875, 18225,
   19321, 21609, 22707, 27225, 27783, 30375, 30625, 32761, 33075, 35937,
   36963, 38025, 39601, 41067, 41503, 50625, 54675, 54925, 55125, 60025,
   64827, 68121, 73441, 75625, 75843, 77175, 83349, 91125, 99225, 107811,
   110889, 114075, 123823, 128547, 131769, 136125, 148225, 151875, 165375, 177147,
   180625, 194481, 204363, 214375, 227529, 231525, 233523, 235225, 264627, 265837,
   273375, 275427, 275625, 290521, 294849, 297675, 299475, 308025, 323433, 332667,
   342225, 369603, 373527, 453789, 455625, 469225, 483025, 494325, 496125, 521667,
   533871, 536787, 540225, 552123, 583443, 600625, 632025, 660969, 680625, 682587,
   694575, 750141, 759375, 765625, 819025, 826281, 826875, 845883, 866761, 874225,
   884547, 950625, 990025]

theorem remaining_count : remaining.length = 123 := by decide +kernel

theorem remaining_nodup : remaining.Nodup := by
  have hc : remaining.IsChain (· < ·) := by decide +kernel
  exact (List.isChain_iff_pairwise.mp hc).imp (fun h => Nat.ne_of_lt h)

private theorem disjoint_bits : bits excluded &&& bits remaining = 0 := by decide +kernel

theorem census_nodup : (excluded ++ remaining).Nodup := by
  refine List.nodup_append.mpr ⟨excluded_nodup, remaining_nodup, ?_⟩
  rintro x hx y hy rfl
  have h := congrArg (fun n : ℕ => n.testBit x) disjoint_bits
  simp [Nat.testBit_and, (bits_spec _ _).mpr hx, (bits_spec _ _).mpr hy] at h

private theorem coverage_bits : bits candidates = bits (excluded ++ remaining) := by decide +kernel

theorem mem_census_iff {c : ℕ} :
    c ∈ excluded ++ remaining ↔ Odd c ∧ c ≤ 1000000 ∧ Powerful c := by
  rw [← mem_candidates_iff, ← bits_spec, ← bits_spec, coverage_bits]

theorem census_count : (excluded ++ remaining).length = 767 := by
  rw [List.length_append, excluded_count, remaining_count]

/-- The conclusion is uniform in the exponent and has no hypothesis on the
size of the simple-prime support. -/
theorem remaining_of_balance {a c : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hc : Odd c) (hcap : c ≤ 1000000) (hpow : Powerful c)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2 ^ a * c)
    (hb : sigma (2 ^ a * c) * shifts S = 2 * (2 ^ a * c) * supportProd S) :
    c ∈ remaining := by
  rcases List.mem_append.mp (mem_census_iff.mpr ⟨hc, hcap, hpow⟩) with he | hr
  · exact (excluded_no_balance he ha hc hS hb).elim
  · exact hr

end Erdos1052.ForcedCore
