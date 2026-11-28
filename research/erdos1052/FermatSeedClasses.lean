import research.erdos1052.FermatSeedTable

/-!
# Exponent restrictions from the six Fermat-seed certificate families
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

def classCandidates (k : ℕ) : List ℕ :=
  remaining.filter fun c => !(rejectedAt k).contains c

theorem classCandidates_nodup (k : ℕ) : (classCandidates k).Nodup :=
  remaining_nodup.filter _

theorem classCandidate_counts :
    (List.range 6).map (fun k => (classCandidates k).length) = [79, 65, 47, 45, 6, 0] := by
  decide +kernel

theorem classCandidates_of_completion {c k m : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hcap : c ≤ 1000000) (hp : Powerful c) (H : Completion (2^k*(2*m+1)) c S) :
    c ∈ classCandidates k := by
  have hr : c ∈ remaining := by
    rcases List.mem_append.mp (mem_census_iff.mpr ⟨hc, hcap, hp⟩) with he | hr
    · exact (excluded_no_completion he H).elim
    · exact hr
  have hn : c ∉ rejectedAt k := fun hx => rejected_no_completion hx H
  simpa [classCandidates] using And.intro hr hn

/-- Cores excluded when the exponent has 2-adic valuation zero through five. -/
def needs64 : List ℕ := remaining.filter fun c =>
  (List.range 6).all fun k => (rejectedAt k).contains c

theorem needs64_count : needs64.length = 34 := by decide +kernel

theorem needs64_nodup : needs64.Nodup := remaining_nodup.filter _

/-- Split all exponents into the first n possible 2-adic valuations and
the single remaining divisibility condition. This includes the zero exponent. -/
theorem twoPower_dvd_or_class (a n : ℕ) :
    2 ^ n ∣ a ∨ ∃ k < n, ∃ m : ℕ, a = 2^k * (2*m+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨d, hd⟩ | ⟨k, hk, m, he⟩
    · rcases Nat.even_or_odd d with ⟨j, hj⟩ | ⟨j, hj⟩
      · left
        exact ⟨j, by rw [hd, hj, pow_succ]; ring⟩
      · right
        exact ⟨n, by omega, j, by rw [hd, hj]⟩
    · exact Or.inr ⟨k, by omega, m, he⟩

theorem sixtyFour_dvd_exponent {a c : ℕ} {S : Finset ℕ} (hc : c ∈ needs64)
    (H : Completion a c S) : 64 ∣ a := by
  have hmem := (List.mem_filter.mp hc).2
  have rule (k m : ℕ) (hk : k < 6) (he : a = 2^k * (2*m+1)) : False := by
    have h := List.all_eq_true.mp hmem k (List.mem_range.mpr hk)
    have hbad : c ∈ rejectedAt k := by simpa using h
    rw [he] at H
    exact rejected_no_completion hbad H
  rcases twoPower_dvd_or_class a 6 with hd | ⟨k, hk, m, he⟩
  · exact hd
  · exact (rule k m hk he).elim

end Erdos1052.ForcedCore
