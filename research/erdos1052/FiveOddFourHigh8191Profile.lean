import research.erdos1052.FiveOddFourHigh2539Profile
import research.erdos1052.FiveOddFour4999Suppliers

/-! A weighted bound when the simple supplier of 8191 is at least 163819. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourHigh8191Special : Finset ℕ := insert 4999 (insert 5119 (insert 8191 oddFourHigh2539Special))

set_option maxRecDepth 16000 in
theorem five_odd_four_high8191_excludes_with {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight} {special : Finset ℕ}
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
    (cap4999 : (5408918/5408916:ℚ)≤profileWeight rows 4999)
    (cap5119 : (2620928/2620926:ℚ)≤profileWeight rows 5119)
    (cap8191 : (163820/163818:ℚ)≤profileWeight rows 8191)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourHigh8191Special → q∣1+p →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨r,hr,k,shift,_,lo⟩ := source997
    exact ⟨r,hr,⟨k,shift⟩,lo⟩
  have p487 := (five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four
    core no313 p997 source997' 487 (by decide)).1
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  obtain ⟨t,ht,dt,lt⟩ := source8191
  apply five_odd_four_high2539_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179 link29179
    cap2557 link2557 cap2539 link2539 gap prime balance odd no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 mp m2 m5 absent
  intro p hp q hq sq notBase div
  have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
  by_cases here : q∈oddFourHigh8191Special
  swap
  · exact chargeExtra p hp q hq sq here div
  simp only [oddFourHigh8191Special,Finset.mem_insert] at here
  rcases here with rfl|rfl|rfl|base
  · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_4999_needs_large_supplier prime balance no2mod3 core fourDvd p487 hq
    have lower : 5408917≤p := by
      rwa [unique 4999 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 5408917≤5408918/5408916 by norm_num [terminalFactor]).trans cap4999)
  · obtain ⟨r,hr,dr,lr⟩ := five_odd_four_5119_needs_large_supplier prime balance no2mod3 core fourDvd p487 hq
    have lower : 2620927≤p := by
      rwa [unique 5119 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 2620927≤2620928/2620926 by norm_num [terminalFactor]).trans cap5119)
  · have lower : 163819≤p := by
      rwa [unique 8191 (prime _ hq).1 (by decide) (by decide) p hp t ht dp dt]
    exact directed_profile_charge_at checked (by decide) lower
      ((show terminalFactor 163819≤163820/163818 by norm_num [terminalFactor]).trans cap8191)
  · exact (notBase base).elim

set_option maxRecDepth 16000 in
theorem five_odd_four_high8191_excludes {a e missing cut : ℕ} {P : Finset ℕ} {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourHigh8191Special (oddFourHigh1459Edge missing) rows = true)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  apply five_odd_four_high8191_excludes_with cutMin checked slotCap cap1249 cap1459 cap29179
    link29179 cap2557 link2557 cap2539 link2539 cap4999 cap5119 cap8191 gap prime balance odd
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
    source2539 source8191 mp m2 m5 absent
  intro _ _ _ _ yes no _
  exact (no yes).elim

end Erdos1052.ForcedCore
