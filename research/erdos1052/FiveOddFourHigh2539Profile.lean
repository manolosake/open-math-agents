import research.erdos1052.FiveOddFourHigh2557Next

/-! The weighted bound when 2539 has a large simple supplier. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh2539Special : Finset ℕ := insert 127 (insert 2539 oddFourHigh2557Special)

set_option maxRecDepth 16000 in
theorem five_odd_four_high2539_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (46688/46686:ℚ)≤profileWeight rows 1459)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (cap2557 : (127850/127848:ℚ)≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (cap2539 : (126950/126948:ℚ)≤profileWeight rows 2539)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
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
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh2539Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have p2539 := five_odd_four_997_forces_2539_with_large_2557_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨t,ht,dt,lt⟩ := source2539
  apply five_odd_four_high2557_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179 link29179
    cap2557 link2557 gap prime balance odd no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 mp m2 m5 absent
  intro p hp q hq sq notBase div
  have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
  by_cases first : q=127
  · subst q
    rw [unique 127 (by norm_num) (by decide) (by decide) p hp 2539 p2539 dp (by decide)]
    exact link2539
  by_cases second : q=2539
  · subst q
    have lower : 126949≤p := by
      rwa [unique 2539 (prime _ p2539).1 (by decide) (by decide) p hp t ht dp dt]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 126949≤126950/126948 by norm_num [terminalFactor]).trans cap2539)
  apply chargeExtra p hp q hq sq _ div
  intro h
  simp only [oddFourHigh2539Special,Finset.mem_insert] at h
  rcases h with h|h|h
  · exact first h
  · exact second h
  · exact notBase h

set_option maxRecDepth 16000 in
theorem five_odd_four_high2539_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourHigh2539Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (46688/46686:ℚ)≤profileWeight rows 1459)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (cap2557 : (127850/127848:ℚ)≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (cap2539 : (126950/126948:ℚ)≤profileWeight rows 2539)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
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
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_high2539_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179 link29179
    cap2557 link2557 cap2539 link2539 gap prime balance odd no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 mp m2 m5 absent
  intro _ _ _ _ yes no _
  exact (no yes).elim

end Erdos1052.ForcedCore
