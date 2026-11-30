import research.erdos1052.FiveOddFourDeepChainMandatoryRootsAt29179Data
import research.erdos1052.FiveOddFourRootPruning

/-! Three mandatory roots obtained by deleting one factor at a time. -/

namespace Erdos1052.ForcedCore

open MandatoryRootsAt29179

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 512 in
private theorem missing_root_excluded {a e p i j : ℕ} {P : Finset ℕ}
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
    (mp : p.Prime) (m2 : p≠2) (m5 : p≠5) (small : p≤57600000)
    (first : i∈Finset.Icc 1 26) (second : j∈Finset.range 13) (formula : 2^i*5^j-1=p)
    (oddIndex : Odd (i+j)) (retained : oddFourDeepChainMandatoryRootsAt29179Keep p=true)
    (margin : (20000221/10000000:ℚ)/abundance p < 2) (absent : p∉P) : False := by
  have aLower := five_odd_four_core_binary_exponent_at_least_37
    (by omega : 0<a) prime balance core
  have slotCap : ∀ s∈oddFourHigh1459Slots,
      abundance s.2*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows s.2≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows s.1 := by decide +kernel
  have cap2557 : (526742/526740:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2557 := by decide +kernel
  have cap2539 : (20312000/20311839:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2539 := by decide +kernel
  have cap8191 : (1048448/1048446:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 8191 := by decide +kernel
  have cap4999 : (6008798/6008796:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 4999 := by decide +kernel
  have cap5119 : (4095200/4095198:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 5119 := by decide +kernel
  have cap29179 : (14939648/14939646:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 29179 := by decide +kernel
  have cap127849 : (40911680/40911678:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 127849 := by decide +kernel
  have cap126949 : (40623680/40623678:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 126949 := by decide +kernel
  have cap163819 : (65199962/65199960:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 163819 := by decide +kernel
  have cap19477 : (12192602/12192600:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 19477 := by decide +kernel
  have cap389539 : (49860992/49860990:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 389539 := by decide +kernel
  have cap49957 : (25577984/25577982:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 49957 := by decide +kernel
  have cap255847 : (92616614/92616612:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 255847 := by decide +kernel
  have cap623263 : (4986104/4986102:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 623263 := by decide +kernel
  have cap62497 : (4999760/4999758:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 62497 := by decide +kernel
  have cap1249939 : (182491094/182491092:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1249939 := by decide +kernel
  have cap9999511 : (319984352/319984350:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 9999511 := by decide +kernel
  have cap2497849 : (304737578/304737576:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2497849 := by decide +kernel
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 31981 := by decide +kernel
  have cap262111 : (13105550/13105548:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 262111 := by decide +kernel
  have cap524221 : (16775072/16775070:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 524221 := by decide +kernel
  have cap2620927 : (20967416/20967414:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2620927 := by decide +kernel
  have cap5408917 : (108178340/108178338:ℚ)≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 5408917 := by decide +kernel
  have link127849 : abundance 127849*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 127849≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2557 :=
    by decide +kernel
  have link126949 : abundance 126949*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 126949≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2539 :=
    by decide +kernel
  have link163819 : abundance 163819*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 163819≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 8191 :=
    by decide +kernel
  have link2557 : abundance 2557*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2557≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1279 :=
    by decide +kernel
  have link2539 : abundance 2539*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2539≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 127 :=
    by decide +kernel
  have link9739 : abundance 9739*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 9739≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 487 :=
    by decide +kernel
  have link19477 : abundance 19477*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 19477≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 9739 :=
    by decide +kernel
  have link24979 : abundance 24979*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 24979≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1249 :=
    by decide +kernel
  have link15991 : abundance 15991*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 15991≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1999 :=
    by decide +kernel
  have link31981 : abundance 31981*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 31981≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 15991 :=
    by decide +kernel
  have link49957 : abundance 49957*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 49957≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 24979 :=
    by decide +kernel
  have link389539 : abundance 389539*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 389539≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 19477 :=
    by decide +kernel
  have link623263 : abundance 623263*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 623263≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 19477 :=
    by decide +kernel
  have link62497 : abundance 62497*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 62497≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 31249 :=
    by decide +kernel
  have link1249939 : abundance 1249939*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1249939≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 62497 :=
    by decide +kernel
  have link29179 : abundance 29179*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 29179≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1459 :=
    by decide +kernel
  have link255847 : abundance 255847*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 255847≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 31981 :=
    by decide +kernel
  have link9999511 : abundance 9999511*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 9999511≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 1249939 :=
    by decide +kernel
  have link2497849 : abundance 2497849*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2497849≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 49957 :=
    by decide +kernel
  have link262111 : abundance 262111*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 262111≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 8191 :=
    by decide +kernel
  have link524221 : abundance 524221*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 524221≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 262111 :=
    by decide +kernel
  have link2620927 : abundance 2620927*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 2620927≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 5119 :=
    by decide +kernel
  have link5408917 : abundance 5408917*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 5408917≤profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 4999 :=
    by decide +kernel
  have restricted : directedProfileOK oddFourDeepChainAt29179Special
      (oddFourHigh1459Edge p) oddFourDeepChainMandatoryRootsAt29179Rows = true :=
    directed_profile_of_restricting_edges rowsChecked (fun _ _ h => high1459_edge_to_11 h)
  have removed : oddFourHigh1459KeepAt p 57600000 (2^i*5^j-1)=false := by
    rw [formula]
    exact high1459_keep_missing_false small
  have roots := directed_root_rectangle_remove
    (keep:=oddFourDeepChainMandatoryRootsAt29179Keep) (by decide : 2≤57600000) rowsChecked
    (fun _ h => high1459_keep_to_11 h) first second removed
  rw [rootProduct] at roots
  let oldFactor := directedRootFilteredFactorAt 57600000 oddFourDeepChainMandatoryRootsAt29179Keep
    oddFourDeepChainMandatoryRootsAt29179Rows i j
  have acPos : 0 < abundance p := by
    have pp : (0:ℚ)<p := by exact_mod_cast mp.pos
    unfold abundance
    positivity
  have factorGe : abundance p ≤ oldFactor := by
    simp only [oldFactor,directedRootFilteredFactorAt,directedRootFactorAt,formula,retained,if_true,
      if_pos oddIndex,if_pos small,if_pos mp]
    exact le_mul_of_one_le_right acPos.le (seededProfile_bounds (directed_profile_ranges rowsChecked) p).1
  have gap : (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284) *
      ((abundance 3*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 3)*
        directedRootRectangleSizedAt 26 13 57600000 (oddFourHigh1459KeepAt p 57600000)
          oddFourDeepChainMandatoryRootsAt29179Rows * directedRootTailFactor 26 13) < 2 := by
    apply lt_of_le_of_lt _ margin
    calc
      _ ≤ (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284) *
          ((abundance 3*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 3)*
            (rootCaps.prod / oldFactor)*directedRootTailFactor 26 13) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by decide +kernel)
        exact mul_le_mul_of_nonneg_left roots (by decide +kernel)
      _ = fullRootBound / oldFactor := by unfold fullRootBound; ring
      _ ≤ (20000221/10000000:ℚ)/oldFactor :=
        div_le_div_of_nonneg_right fullRootBound_le (acPos.le.trans factorGe)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) acPos factorGe
  exact five_odd_four_deep_chain_at29179_excludes (by decide : 2≤57600000) restricted slotCap
    cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949
    cap163819 cap19477 cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap31981 cap262111 cap524221 cap2620927 cap5408917
    link127849 link126949 link163819 link2557 link2539
    link9739 link19477 link24979 link15991 link31981 link49957 link389539 link623263 link62497 link1249939 link29179 link255847 link9999511 link2497849 link262111 link524221 link2620927 link5408917 (by decide : 2 ≤ 26) (by decide : 1 ≤ 13) le_rfl aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 mp m2 m5 absent


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_29179_has_three_more_roots {a e : ℕ} {P : Finset ℕ}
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
    : ({49999,79999,81919}:Finset ℕ)⊆P := by
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl
  · by_contra absent
    exact missing_root_excluded (i:=4) (j:=5) prime balance odd a3 no2mod3 minimum emin four core no313
      p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by norm_num [abundance]) absent
  · by_contra absent
    exact missing_root_excluded (i:=7) (j:=4) prime balance odd a3 no2mod3 minimum emin four core no313
      p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by norm_num [abundance]) absent
  · by_contra absent
    exact missing_root_excluded (i:=14) (j:=1) prime balance odd a3 no2mod3 minimum emin four core no313
      p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by norm_num [abundance]) absent

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_29179_has_root_12799 {a e : ℕ} {P : Finset ℕ}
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
    : 12799∈P := by
  by_contra absent
  exact missing_root_excluded (i:=9) (j:=2) prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by norm_num [abundance]) absent

end Erdos1052.ForcedCore
