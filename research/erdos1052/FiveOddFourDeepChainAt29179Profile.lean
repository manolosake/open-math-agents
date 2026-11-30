import research.erdos1052.FiveOddFourDeepChainClosure46687Supplier
import research.erdos1052.FiveOddFour29179Suppliers

/-! A weighted profile with 29179 as the unique supplier of 1459. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourDeepChainAt29179Special : Finset ℕ :=
  oddFourDeepChainHigh1999Special ∪
    ({31249,62497,1249939,31981,15991,623263,255847,9999511,2497849} ∪ oddFourDeepChainRefinedSupplierPrimes)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_2539_charge_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (charge2539 : ∀ p∈P, 2539∣p+1 → 126949≤p →
      abundance p*profileWeight rows p≤profileWeight rows 2539)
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
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link2557 : abundance 2557*profileWeight rows 2557≤profileWeight rows 1279)
    (link2539 : abundance 2539*profileWeight rows 2539≤profileWeight rows 127)
    (link9739 : abundance 9739*profileWeight rows 9739≤profileWeight rows 487)
    (link19477 : abundance 19477*profileWeight rows 19477≤profileWeight rows 9739)
    (link24979 : abundance 24979*profileWeight rows 24979≤profileWeight rows 1249)
    (link15991 : abundance 15991*profileWeight rows 15991≤profileWeight rows 1999)
    (link31981 : abundance 31981*profileWeight rows 31981≤profileWeight rows 15991)
    (link49957 : abundance 49957*profileWeight rows 49957≤profileWeight rows 24979)
    (link389539 : 389539∈P → abundance 389539*profileWeight rows 389539≤profileWeight rows 19477)
    (link623263 : abundance 623263*profileWeight rows 623263≤profileWeight rows 19477)
    (link62497 : abundance 62497*profileWeight rows 62497≤profileWeight rows 31249)
    (link1249939 : abundance 1249939*profileWeight rows 1249939≤profileWeight rows 62497)
    (link29179 : abundance 29179*profileWeight rows 29179≤profileWeight rows 1459)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link524221 : 524221∈P → abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have exact1459 := (five_odd_four_1459_supplied_by_29179_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2
  have no46687 : 46687∉P := fun hp =>
    five_odd_four_deep_chain_excludes_46687_with_large_supplier_of_19477
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      hp source2557 source2539 source8191 source19477
  have exact24979 := (five_odd_four_24979_supplied_by_49957_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2
  have exact1999 := (five_odd_four_1999_supplied_by_15991_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2
  obtain ⟨p31981,exact15991⟩ := five_odd_four_15991_supplied_by_31981_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477
  have exact31249 := (five_odd_four_31249_supplied_by_62497_with_large_supplier_of_19477
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477).2.1
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨close,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have source997' : ∃ p∈P,997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four core no313
    p997 source997'
  have p823 := (forced 823 (by decide)).1
  apply five_odd_four_deep_chain_high1999_excludes_with_2539_charge_and_root_bound cutMin checked slotCap
    cap2557 charge2539 supplierCharges cap126949 cap163819 cap389539
    link127849 link2557 link2539 link9739 link19477 link24979 iMin jMin tailBound aLower rootBound
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 mp m2 m5 absent
  · intro p hp div
    exact (no46687 (close 46687 (by norm_num) (by decide) (by decide) p hp div)).elim
  · intro p hp div _
    rw [exact1459 p hp div]
    exact link29179
  · intro p hp hq div
    obtain ⟨r,hr,dr,lr⟩ := five_odd_four_49957_needs_supplier prime balance odd fourDvd no2mod3 core hq
    have lower : 2497849≤p := by
      rwa [unique 49957 (prime _ hq).1 (by decide) (by decide) p hp r hr div dr]
    rcases five_odd_four_49957_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link2497849
    · exact directed_profile_charge_at checked (by decide) large
        ((show terminalFactor 25577983≤25577984/25577982 by norm_num [terminalFactor]).trans cap49957)
  · intro p hp div lower
    rcases five_odd_four_19477_refined_high_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
    · exact link389539 hp
    · rcases five_odd_four_19477_next_supplier_cases prime balance no2mod3 core hp div large with rfl|further
      · exact link623263
      · exact directed_profile_charge_at checked (by decide) further
          ((show terminalFactor 12192601≤12192602/12192600 by norm_num [terminalFactor]).trans cap19477)
  · intro p hp _ div
    rw [exact24979 p hp div]
    exact link49957
  · intro p hp div
    rw [exact1999 p hp div]
    exact link15991
  · intro p hp q hq special notBase div
    have dp : q∣p+1 := by simpa only [Nat.add_comm 1 p] using div
    by_cases covered : q∈oddFourDeepChainAt29179Special
    swap
    · exact chargeExtra p hp q hq special covered dp
    rcases Finset.mem_union.mp covered with base|extension
    · exact (notBase base).elim
    rcases Finset.mem_union.mp extension with added|refined
    swap
    · exact five_odd_four_refined_supplier_extra_charge checked cap262111 cap524221 cap2620927 cap5408917
        link524221 prime balance no2mod3 core hp refined dp
    simp only [Finset.mem_insert,Finset.mem_singleton] at added
    rcases added with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [exact31249 p hp dp]
      exact link62497
    · obtain ⟨r,hr,dr,cases⟩ := five_odd_four_62497_supplier_cases prime balance four no2mod3 core hq
      have eq := unique 62497 (prime _ hq).1 (by decide) (by decide) p hp r hr dp dr
      rw [←eq] at cases
      rcases cases with rfl|large
      · exact link1249939
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 4999759≤4999760/4999758 by norm_num [terminalFactor]).trans cap62497)
    · have lower := five_odd_four_1249939_supplier_floor prime balance no2mod3 core hp dp
      rcases five_odd_four_1249939_refined_supplier_cases prime balance no2mod3 core hp dp lower with rfl|large
      · exact link9999511
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 182491093≤182491094/182491092 by norm_num [terminalFactor]).trans cap1249939)
    · obtain ⟨r,hr,dr,bound⟩ := five_odd_four_31981_needs_supplier prime balance odd no2mod3 core fourDvd p31981
      have lower : 255847≤p := by
        rwa [unique 31981 (prime _ p31981).1 (by decide) (by decide) p hp r hr dp dr]
      exact charge31981 p hp dp lower
    · rw [exact15991 p hp dp]
      exact link31981
    · have lower := five_odd_four_623263_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 4986103≤4986104/4986102 by norm_num [terminalFactor]).trans cap623263)
    · have lower := five_odd_four_255847_supplier_floor_after_823 prime balance no2mod3 core hp p823 dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 92616613≤92616614/92616612 by norm_num [terminalFactor]).trans cap255847)
    · have lower := five_odd_four_9999511_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 319984351≤319984352/319984350 by norm_num [terminalFactor]).trans cap9999511)
    · have lower := five_odd_four_2497849_supplier_floor prime balance no2mod3 core hp dp
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 304737577≤304737578/304737576 by norm_num [terminalFactor]).trans cap2497849)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_refined_charges_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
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
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
    (link126949 : abundance 126949*profileWeight rows 126949≤profileWeight rows 2539)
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
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (supplierCharges : OddFourDeepChainSupplierCharges P rows)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have charge2539 := five_odd_four_deep_chain_default_2539_charge checked cap2539 link126949
    prime balance no2mod3 core
  exact five_odd_four_deep_chain_at29179_excludes_with_2539_charge_and_root_bound
    cutMin checked slotCap cap2557 charge2539 cap126949 cap163819 cap19477 cap389539 cap49957
    cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221 cap2620927
    cap5408917 link127849 link2557 link2539 link9739 link19477 link24979 link15991 link31981
    link49957 (fun _ => link389539) link623263 link62497 link1249939 link29179 link9999511 link2497849
    (fun _ => link524221) iMin jMin tailBound aLower rootBound prime balance odd a3 no2mod3 minimum emin four
    core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    mp m2 m5 absent supplierCharges charge31981 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_charges_and_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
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
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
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
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge29179 : ∀ p∈P, 29179∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 29179)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  have source997' : ∃ p∈P, 997∣p+1 ∧ 121633≤p := by
    obtain ⟨p,hp,k,shift,_,lo⟩ := source997
    exact ⟨p,hp,⟨k,shift⟩,lo⟩
  have forced := five_odd_four_997_four_sources prime balance odd no2mod3 minimum emin four core no313
    p997 source997'
  have p487 := (forced 487 (by decide)).1
  have supplierCharges := five_odd_four_refined_supplier_charges checked cap8191 cap4999 cap5119 cap127849
    link163819 link262111 link2620927 link5408917 prime balance no2mod3 core no313 p487 charge29179
  exact five_odd_four_deep_chain_at29179_excludes_with_refined_charges_and_root_bound
    cutMin checked slotCap cap2557 cap2539 cap126949 cap163819 cap19477 cap389539 cap49957 cap255847
    cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221 cap2620927 cap5408917
    link127849 link126949 link2557 link2539 link9739 link19477 link24979 link15991 link31981 link49957
    link389539 link623263 link62497 link1249939 link29179 link9999511 link2497849 link524221 iMin jMin
    tailBound aLower rootBound prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent
    supplierCharges charge31981 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_charges_and_conditional_127849_link {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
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
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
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
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge29179 : ∀ p∈P, 29179∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 29179)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_at29179_excludes_with_charges_and_root_bound
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap127849 cap126949 cap163819 cap19477
    cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111 cap524221
    cap2620927 cap5408917 link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979
    link15991 link31981 link49957 link389539 link623263 link62497 link1249939 link29179 link9999511
    link2497849 link262111 link524221 link2620927 link5408917 iMin jMin tailBound aLower
    ⟨oddFourHigh1459KeepAt missing cut,fun _ _ h => h,gap⟩ prime balance odd a3 no2mod3 minimum emin four
    core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 mp
    m2 m5 absent charge29179 charge31981 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_charges {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight} {special : Finset ℕ}
    (cutMin : 2≤cut)
    (checked : directedProfileOK special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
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
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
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
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P)
    (charge29179 : ∀ p∈P, 29179∣p+1 → abundance p*profileWeight rows p≤profileWeight rows 29179)
    (charge31981 : ∀ p∈P, 31981∣p+1 → 255847≤p →
      abundance p*profileWeight rows p≤profileWeight rows 31981)
    (chargeExtra : ∀ p∈P, ∀ q∈P, q∈special → q∉oddFourDeepChainAt29179Special → q∣p+1 →
      abundance p*profileWeight rows p≤profileWeight rows q) : False := by
  exact five_odd_four_deep_chain_at29179_excludes_with_charges_and_conditional_127849_link
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap127849 cap126949 cap163819
    cap19477 cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap262111
    cap524221 cap2620927 cap5408917 (fun _ => link127849) link126949 link163819 link2557 link2539
    link9739 link19477 link24979 link15991 link31981 link49957 link389539 link623263 link62497
    link1249939 link29179 link9999511 link2497849 link262111 link524221 link2620927 link5408917 iMin
    jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent
    charge29179 charge31981 chargeExtra

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_root_bound {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap29179 : (14939648/14939646:ℚ)≤profileWeight rows 29179)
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
    (cap31981 : (1023392/1023390:ℚ)≤profileWeight rows 31981)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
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
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
    (iMin : 2 ≤ iMax) (jMin : 1 ≤ jCount) (tailBound : directedRootTailFactor iMax jCount≤tail)
    (aLower : minA≤a)
    (rootBound : OddFourHigh1459RootBound P rows missing cut iMax jCount minA tail)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  exact five_odd_four_deep_chain_at29179_excludes_with_charges_and_root_bound cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119
    cap127849 cap126949 cap163819 cap19477 cap389539 cap49957 cap255847 cap623263 cap62497
    cap1249939 cap9999511 cap2497849 cap262111 cap524221 cap2620927 cap5408917
    link127849 link126949 link163819 link2557 link2539 link9739 link19477 link24979 link15991 link31981
    link49957 link389539 link623263 link62497 link1249939 link29179 link9999511 link2497849
    link262111 link524221 link2620927 link5408917 iMin jMin tailBound aLower rootBound prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 mp m2 m5 absent
    (by
      intro p hp div
      have lower := five_odd_four_29179_supplier_floor_after_1459 prime balance no2mod3 core p1459 hp div
      exact directed_profile_charge_at checked (by decide) lower
        ((show terminalFactor 14939647≤14939648/14939646 by norm_num [terminalFactor]).trans cap29179))
    (by
      intro p hp div lower
      rcases five_odd_four_31981_refined_supplier_cases prime balance no2mod3 core hp div lower with rfl|large
      · exact link255847
      · exact directed_profile_charge_at checked (by decide) large
          ((show terminalFactor 1023391≤1023392/1023390 by norm_num [terminalFactor]).trans cap31981))
    (fun _ _ _ _ mem outside _ => (outside mem).elim)

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes_with_conditional_127849_link {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap29179 : (14939648/14939646:ℚ)≤profileWeight rows 29179)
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
    (cap31981 : (1023392/1023390:ℚ)≤profileWeight rows 31981)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
    (link127849 : 127849∈P → abundance 127849*profileWeight rows 127849≤profileWeight rows 2557)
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
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  exact five_odd_four_deep_chain_at29179_excludes_with_root_bound
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949 cap163819
    cap19477 cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap31981
    cap262111 cap524221 cap2620927 cap5408917 link127849 link126949 link163819 link2557 link2539 link9739
    link19477 link24979 link15991 link31981 link49957 link389539 link623263 link62497 link1249939
    link29179 link255847 link9999511 link2497849 link262111 link524221 link2620927 link5408917 iMin jMin
    tailBound aLower ⟨oddFourHigh1459KeepAt missing cut,fun _ _ h => h,gap⟩ prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 mp m2 m5 absent

set_option maxRecDepth 16000 in
theorem five_odd_four_deep_chain_at29179_excludes {a e missing cut iMax jCount minA : ℕ} {tail : ℚ} {P : Finset ℕ}
    {rows : List ParentWeight}
    (cutMin : 2≤cut)
    (checked : directedProfileOK oddFourDeepChainAt29179Special (oddFourHigh1459Edge missing) rows = true)
    (slotCap : ∀ s∈oddFourHigh1459Slots, abundance s.2*profileWeight rows s.2≤profileWeight rows s.1)
    (cap2557 : (526742/526740:ℚ)≤profileWeight rows 2557)
    (cap2539 : (20312000/20311839:ℚ)≤profileWeight rows 2539)
    (cap8191 : (1048448/1048446:ℚ)≤profileWeight rows 8191)
    (cap4999 : (6008798/6008796:ℚ)≤profileWeight rows 4999)
    (cap5119 : (4095200/4095198:ℚ)≤profileWeight rows 5119)
    (cap29179 : (14939648/14939646:ℚ)≤profileWeight rows 29179)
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
    (cap31981 : (1023392/1023390:ℚ)≤profileWeight rows 31981)
    (cap262111 : (13105550/13105548:ℚ)≤profileWeight rows 262111)
    (cap524221 : (16775072/16775070:ℚ)≤profileWeight rows 524221)
    (cap2620927 : (20967416/20967414:ℚ)≤profileWeight rows 2620927)
    (cap5408917 : (108178340/108178338:ℚ)≤profileWeight rows 5408917)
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
    (link255847 : abundance 255847*profileWeight rows 255847≤profileWeight rows 31981)
    (link9999511 : abundance 9999511*profileWeight rows 9999511≤profileWeight rows 1249939)
    (link2497849 : abundance 2497849*profileWeight rows 2497849≤profileWeight rows 49957)
    (link262111 : abundance 262111*profileWeight rows 262111≤profileWeight rows 8191)
    (link524221 : abundance 524221*profileWeight rows 524221≤profileWeight rows 262111)
    (link2620927 : abundance 2620927*profileWeight rows 2620927≤profileWeight rows 5119)
    (link5408917 : abundance 5408917*profileWeight rows 5408917≤profileWeight rows 4999)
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
    (mp : missing.Prime) (m2 : missing≠2) (m5 : missing≠5) (absent : missing∉P) : False := by
  exact five_odd_four_deep_chain_at29179_excludes_with_conditional_127849_link
    cutMin checked slotCap cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949
    cap163819 cap19477 cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849
    cap31981 cap262111 cap524221 cap2620927 cap5408917 (fun _ => link127849) link126949 link163819
    link2557 link2539 link9739 link19477 link24979 link15991 link31981 link49957 link389539 link623263
    link62497 link1249939 link29179 link255847 link9999511 link2497849 link262111 link524221 link2620927
    link5408917 iMin jMin tailBound aLower gap prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5
    absent

end Erdos1052.ForcedCore
