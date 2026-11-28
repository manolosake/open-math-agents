import research.erdos1052.WindowCertificate

/-!
# The unique unitary perfect balance with repeated odd core 9

Jennifer DeBoer proved the uniqueness of 90 in this class in 1993. This
Lean proof obtains her classification from a sparse prime-parent profile.
The exponent of two and the squarefree support are unbounded.
https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

private def nineRow : WindowRecord := ⟨9, [3, 3], [5], [3], 1,
    [⟨3, 3, 1121351/1000000⟩, ⟨7, 1, 272507/250000⟩, ⟨11, 3, 205581/200000⟩,
     ⟨13, 6, 126521/125000⟩, ⟨17, 3, 50891/50000⟩, ⟨31, 1, 1018831/1000000⟩,
     ⟨43, 5, 1004543/1000000⟩, ⟨61, 6, 501199/500000⟩, ⟨67, 5, 250713/250000⟩,
     ⟨101, 4, 200397/200000⟩, ⟨103, 3, 200487/200000⟩, ⟨127, 5, 1001503/1000000⟩,
     ⟨257, 5, 1000649/1000000⟩, ⟨401, 6, 1000357/1000000⟩, ⟨487, 5, 1000343/1000000⟩,
     ⟨617, 1, 250203/250000⟩, ⟨761, 6, 250047/250000⟩],
    [⟨[5], .exactSupport⟩, ⟨[], .prime 5⟩, ⟨[5], .prime 3⟩,
     ⟨[5, 17], .prime 3⟩, ⟨[5, 11], .prime 3⟩, ⟨[], .prime 5⟩,
     ⟨[5, 43, 11], .prime 3⟩]⟩

private theorem nineRow_valid : nineRow.valid = true := by decide +kernel

theorem coreNine_balance_iff {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*9) :
    sigma (2^a*9)*shifts S = 2*(2^a*9)*supportProd S ↔ a=1 ∧ S={5} := by
  constructor
  · intro hb
    have H : Completion a 9 S := completion_of_balance ha (by decide) hS hb
    have ho : ∀ p ∈ S, p ≠ 2 := by
      rintro p hp rfl
      exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') 9)
    have h := nineRow.classify nineRow_valid H ha (by decide) ho
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨rfl,rfl⟩
    decide +kernel

theorem coreNine_value {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ ¬p ∣ 2^a*9)
    (hb : sigma (2^a*9)*shifts S = 2*(2^a*9)*supportProd S) :
    2^a*9*supportProd S = 90 := by
  obtain ⟨rfl,rfl⟩ := (coreNine_balance_iff ha hS).mp hb
  decide +kernel

end Erdos1052.ForcedCore
