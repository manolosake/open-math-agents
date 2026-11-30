import BandwidthBijection
import BandwidthCertificateStart
import BandwidthLower

namespace BandwidthMinimality
open OMA.S_oeis_a259783 BandwidthField BandwidthFiveCertified

/-- The complete A259783 statement follows from matching the remaining packed
residues modulo five to the circular transfer on the indicated finite interval. -/
theorem of_remaining_residues
    (rest : ∀ i : ℕ, 12 ≤ i → i < 185780 → (reduce S).coeff i =
      (BandwidthCircularTrace.distribution (w := 10) (by decide) i
        (BandwidthCircularTrace.observed 10 i) : ZMod 5)) :
    type_of% @OMA.S_oeis_a259783.main := by
  refine ⟨BandwidthOrbits.actual_recurrence, ?_⟩
  obtain ⟨c, hc⟩ := BandwidthOrbits.actual_recurrence
  rintro r N ⟨t, law⟩
  exact BandwidthRestart.minimal (D := 92889) (fun n => (sequence n : ℚ)) c
    (fun n => hc n (Nat.zero_le n)) (BandwidthCertificateStart.remaining rest) r N t law

end BandwidthMinimality

#print axioms BandwidthMinimality.of_remaining_residues
