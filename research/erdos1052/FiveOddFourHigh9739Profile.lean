import research.erdos1052.FiveOddFourHigh8191Next

/-! A weighted bound when the simple supplier of 9739 is at least 486949. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh9739After8191Special : Finset ℕ := insert 487 (insert 9739 oddFourHigh8191Special)

set_option maxRecDepth 16000 in
theorem five_odd_four_high9739_after_8191_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourHigh9739After8191Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap1249 : (24980/24978:ℚ)≤profileWeight rows 1249)
    (cap1459 : (46688/46686:ℚ)≤profileWeight rows 1459)
    (cap29179 : (4260134/4260132:ℚ)≤profileWeight rows 29179)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (cap2557 : (127850/127848:ℚ)≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (cap2539 : (126950/126948:ℚ)≤profileWeight rows 2539)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap8191 : (163820/163818:ℚ)≤profileWeight rows 8191)
    (cap9739 : (486950/486948:ℚ)≤profileWeight rows 9739)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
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
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source9739 : ∃ p∈P,9739∣p+1 ∧ 486949≤p)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  have p9739 := five_odd_four_997_forces_9739_with_large_8191_supplier prime balance odd no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨t,ht,dt,lt⟩ := source9739
  apply five_odd_four_high8191_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179 link29179
    cap2557 link2557 cap2539 link2539 cap4999 cap5119 cap8191 gap prime balance odd no2mod3 minimum
    emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    mp m2 m5 absent
  intro p hp q _ sq notBase div
  have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
  simp only [oddFourHigh9739After8191Special,Finset.mem_insert] at sq
  rcases sq with rfl|rfl|base
  · rw [unique 487 (by norm_num) (by decide) (by decide) p hp 9739 p9739 dp (by decide)]
    exact link9739
  · have lower : 486949≤p := by
      rwa [unique 9739 (prime _ p9739).1 (by decide) (by decide) p hp t ht dp dt]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 486949≤486950/486948 by norm_num [terminalFactor]).trans cap9739)
  · exact (notBase base).elim

end Erdos1052.ForcedCore
