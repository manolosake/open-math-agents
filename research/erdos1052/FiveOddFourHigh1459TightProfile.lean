import research.erdos1052.FiveOddFourHigh1459Profile
import research.erdos1052.FiveOddFour1459Next

/-! The refined bound on the supplier of 1459 and its possible next link. -/

namespace Erdos1052.ForcedCore

def oddFourHigh1459TightSpecial : Finset ℕ := insert 29179 oddFourHigh1459Special

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_tight_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (46688/46686:ℚ)≤profileWeight rows 1459)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh1459TightSpecial → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  apply five_odd_four_high1459_excludes_with cutMin checked slotCap cap1249 gap prime balance odd
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 mp m2 m5 absent
  · intro p hp div lo
    rcases five_odd_four_1459_large_supplier_cases prime balance no2mod3 core hp div lo with rfl | large
    · exact link29179
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 46687≤46688/46686 by norm_num [terminalFactor]).trans cap1459)
  · intro p hp q hq sq notBase div
    by_cases same : q=29179
    · subst q
      have dp : 29179∣p+1 := by simpa only [Nat.add_comm 1 p] using div
      have lower := five_odd_four_29179_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 4260133≤4260134/4260132 by norm_num [terminalFactor]).trans cap29179)
    · apply chargeExtra p hp q hq sq _ div
      intro h
      simp only [oddFourHigh1459TightSpecial,Finset.mem_insert] at h
      exact h.elim same notBase

set_option maxRecDepth 16000 in
theorem five_odd_four_high1459_tight_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourHigh1459TightSpecial (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (46688/46686:ℚ)≤profileWeight rows 1459)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleAt cut (oddFourHigh1459KeepAt missing cut) rows/(1-directedRootTailLoss)) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_high1459_tight_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179
    link29179 gap prime balance odd no2mod3 minimum emin four core no313 p997 p1459 source127
    source997 source1459 mp m2 m5 absent
  intro _ _ _ _ yes no _
  exact (no yes).elim

end Erdos1052.ForcedCore
