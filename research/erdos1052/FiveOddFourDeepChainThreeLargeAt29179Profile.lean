import research.erdos1052.FiveOddFourDeepChainMissing102397At29179Supplier

/-! A weighted bound when the suppliers of 997, 31981 and 102397 are all large. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainThreeLargeAt29179Special : Finset ℕ :=
  oddFourDeepChainAt29179Special ∪ {1023391,14939647,102397}

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_three_large_at29179_excludes {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainThreeLargeAt29179Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap29179 : (28945568/28945566:ℚ)≤profileWeight rows 29179)
    (cap127849 : (40911680/40911678:ℚ)≤profileWeight rows 127849)
    (cap126949 : (40623680/40623678:ℚ)≤profileWeight rows 126949)
    (cap163819 : (65199962/65199960:ℚ)≤profileWeight rows 163819)
    (cap19477 : (12192602/12192600:ℚ)≤profileWeight rows 19477)
    (cap389539 : (49860992/49860990:ℚ)≤profileWeight rows 389539)
    (cap49957 : (25577984/25577982:ℚ)≤profileWeight rows 49957)
    (cap255847 : (92616614/92616612:ℚ)≤profileWeight rows 255847)
    (cap623263 : (4986104/4986102:ℚ)≤profileWeight rows 623263)
    (cap62497 : (4999760/4999758:ℚ)≤profileWeight rows 62497)
    (cap1249939 : (182491094/182491092:ℚ)≤profileWeight rows 1249939)
    (cap9999511 : (319984352/319984350:ℚ)≤profileWeight rows 9999511)
    (cap2497849 : (304737578/304737576:ℚ)≤profileWeight rows 2497849)
    (cap31981 : (4093568/4093566:ℚ)≤profileWeight rows 31981)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (cap1023391 : (20467820/20467818:ℚ)≤profileWeight rows 1023391)
    (cap14939647 : (746982350/746982348:ℚ)≤profileWeight rows 14939647)
    (cap102397 : (20479400/20479398:ℚ)≤profileWeight rows 102397)
    (link127849 : abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
    (link163819 : abundance 163819*profileWeight rows 163819≤profileWeight rows 8191)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link15991 : abundance 15991*profileWeight rows 15991≤profileWeight rows 1999)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
    (link389539 : abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (link623263 : abundance 623263*profileWeight rows 623263≤profileWeight rows 19477)
    (link62497 : abundance 62497*profileWeight rows 62497≤profileWeight rows 31249)
    (link1249939 : abundance 1249939*profileWeight rows 1249939≤profileWeight rows 62497)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link1023391 : abundance 1023391*profileWeight rows 1023391≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
    (link14939647 : abundance 14939647*profileWeight rows 14939647≤profileWeight rows 29179)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (gap : (1+1/(2:ℚ)^minA)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight rows 3)*
      directedRootRectangleSizedAt iMax jCount cut (oddFourHigh1459KeepAt missing cut) rows*tail) < 2)
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (no255847 : 255847∉P) (no204793 : 204793∉P)
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  apply five_odd_four_deep_chain_at29179_excludes_with_charges cutMin checked slotCap
    cap2557 cap2539 cap8191 cap4999 cap5119 cap127849 cap126949 cap163819 cap19477 cap389539 cap49957
    cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221 cap2620927 cap5408917
    link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 link15991 link31981
    link49957 link389539 link623263 link62497 link1249939 link29179 link9999511 link2497849
    link262111 link524221 link2620927 link5408917 iMin jMin tailBound aLower gap prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 mp m2 m5 absent
  · intro p hp div
    have floor := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
    rcases five_odd_four_29179_next_supplier_cases prime balance no2mod3 core hp div floor with rfl|large
    · exact link14939647
    · have lower := five_odd_four_29179_large_supplier_floor prime balance no2mod3 core hp div large
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 28945567≤28945568/28945566 by norm_num [terminalFactor]).trans cap29179)
  · intro p hp div floor
    rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div floor with rfl|large
    · exact (no255847 hp).elim
    · rcases five_odd_four_31981_next_supplier_cases prime balance no2mod3 core hp div large with rfl|tail
      · exact link1023391
      · exact directed_profile_charge_at checked (by decide) tail
          ((show terminalFactor 4093567≤4093568/4093566 by norm_num [terminalFactor]).trans cap31981)
  · intro p hp q hq special outside div
    rcases Finset.mem_union.mp special with base|extra
    · exact (outside base).elim
    simp only [Finset.mem_insert,Finset.mem_singleton] at extra
    rcases extra with rfl|rfl|rfl
    · have lower := five_odd_four_1023391_supplier_floor prime balance no2mod3 core hp div
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 20467819≤20467820/20467818 by norm_num [terminalFactor]).trans cap1023391)
    · obtain ⟨r,hr,dr,bound⟩ := five_odd_four_14939647_needs_large_supplier prime balance fourDvd no2mod3 core hq
      have lower : 746982349≤p := by
        rwa [unique 14939647 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr]
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 746982349≤746982350/746982348 by norm_num [terminalFactor]).trans cap14939647)
    · obtain ⟨r,hr,dr,options⟩ := five_odd_four_102397_supplier_cases prime balance odd fourDvd no2mod3 core hq
      rw [←unique 102397 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr] at options
      have lower := options.resolve_left (fun eq => no204793 (eq ▸ hp))
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 20479399≤20479400/20479398 by norm_num [terminalFactor]).trans cap102397)

end Erdos1052.ForcedCore
