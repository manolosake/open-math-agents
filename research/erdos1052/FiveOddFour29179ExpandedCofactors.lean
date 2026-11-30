import research.erdos1052.FiveOddFour29179LargeSupplierFloors
import research.erdos1052.FiveOddFour29179ProfileSupport

/-! Classify larger cofactors using the intermediate support in the 29179 case. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private def longChainAvailablePrimes (early : Bool) : Finset ℕ :=
  (oddFour29179AvailableLargeCofactorPrimes early).erase 8191 ∪
    oddFour29179CandidatesToProfileCutoff early

set_option maxRecDepth 8000 in
private def expandedCommonCofactors : List ℕ :=
  [2, 8, 20, 32, 50, 80, 128, 200, 320, 500, 512, 800, 1250, 1280, 2000, 2048, 3200, 5000, 5120,
   8000, 8192, 9998, 10238, 12500, 12800, 20000, 20480, 25406, 25598, 31250, 32000, 32768, 38954,
   39992, 40952, 40958, 50000, 51200, 58358, 80000, 81920, 82298, 99914, 99980, 99998, 101624, 102380,
   102392, 124994, 125000, 128000, 131072, 155816, 159968, 159998, 163808, 163832, 163838, 200000,
   204800, 233432, 249950, 253898, 254060, 255698, 255950, 255980, 312500, 320000, 327680, 329192,
   389540, 398798, 399656, 399920, 399992, 399998, 406496, 409520, 409568, 409580, 409586, 499976,
   500000, 511694, 512000, 524288, 583580, 623264, 635150, 639872, 639950, 639992, 655232, 655328,
   655352, 658382, 779078, 781250, 800000, 819158, 819200, 822980, 933728, 973850, 999140, 999800,
   999980, 1015592, 1016240, 1022792, 1023800, 1023920, 1023950, 1048574, 1246526, 1249940, 1250000,
   1270298, 1279898, 1280000, 1310702, 1310720, 1316768, 1458950, 1558160, 1595192, 1598624, 1599680,
   1599968, 1599980, 1599992, 1599998, 1625984, 1638080, 1638272, 1638314, 1638320, 1638344, 1638380,
   1999904, 1999958, 2000000, 2046776, 2047898, 2048000, 2057450, 2097146, 2097152, 2334320, 2493056,
   2497850, 2499500, 2499878, 2499950, 2499998, 2538980, 2540600, 2556980, 2559488, 2559500, 2559800,
   2559968, 2620928, 2621312, 2621408, 2621438]

private def expandedCofactorList (early : Bool) : List ℕ :=
  expandedCommonCofactors ++
    (if early then [327638, 1310552] else [524222, 1048442, 2096888])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem expandedCofactorList_nodup (early : Bool) : (expandedCofactorList early).Nodup := by
  cases early <;> decide +kernel

def oddFour29179ExpandedCofactors (early : Bool) : Finset ℕ :=
  ⟨expandedCofactorList early, Multiset.coe_nodup.mpr (expandedCofactorList_nodup early)⟩

set_option maxRecDepth 16000 in
theorem oddFour29179ExpandedCofactors_card :
    (oddFour29179ExpandedCofactors true).card=169 ∧ (oddFour29179ExpandedCofactors false).card=170 := by
  decide +kernel

set_option maxRecDepth 8000 in
private def longChainCommonAdditionalCofactors : List ℕ :=
  [2633528, 2633534, 3116312, 3124850, 3125000, 3200000, 3276632, 3276800, 3291920, 3734912, 3895400,
   3987980, 3996560, 3999200, 3999914, 3999920, 3999950, 3999980, 4062368, 4064960, 4091168, 4095200,
   4095680, 4095800, 4095860, 4095950, 4194296, 4986104, 4995698, 4999760, 4999898, 4999994, 5000000,
   5081192, 5116940, 5119592, 5120000, 5241854, 5242808, 5242880, 5267072, 5835800, 6232640, 6248750,
   6249998, 6347450, 6351500, 6380768, 6392450, 6394496, 6398720, 6398750, 6399500, 6399872, 6399920,
   6399968, 6399992, 6503936, 6552320, 6553088, 6553256, 6553280, 6553376, 6553520, 6553598, 6583820,
   6583838, 7790780, 7812500, 7999616, 7999832, 7999898, 8000000, 8187104, 8190398, 8191580, 8191592,
   8191598, 8192000, 8229800, 8388584, 8388608, 9337280, 9738500, 9969950, 9972206, 9972224, 9991400,
   9998000, 9999512, 9999518, 9999800, 9999950, 9999992, 9999998, 10155920, 10162382, 10162400,
   10227920, 10237952, 10238000, 10239200, 10239500, 10239650, 10239872, 10483712, 10485248, 10485614,
   10485632, 10485740, 10485752, 10534112, 10534136, 12465248, 12465260, 12499400, 12500000, 12702980,
   12792350, 12798980, 12800000, 13106528, 13107020, 13107200, 13167680, 14589500, 14939648, 15581600,
   15624998, 15878750, 15951920, 15986240, 15996800, 15998750, 15999656, 15999680, 15999800, 15999920,
   15999980, 16249472, 16259840, 16364672, 16380794, 16380800, 16382720, 16383140, 16383200, 16383440,
   16383800, 16459550, 16777184, 19476950, 19531250, 19944416, 19982792, 19999022, 19999040, 19999580,
   19999592, 19999976, 19999982, 20000000, 20324768, 20467760, 20478368, 20478950, 20478980, 20480000,
   20574500, 20967416, 20971226, 20971232, 20971460, 20971502, 20971520, 21068288, 23343200, 24346250,
   24930518, 24930560, 24978500]

private def longChainCofactorList (early : Bool) : List ℕ :=
  expandedCofactorList early ++ longChainCommonAdditionalCofactors ++
    (if early then [3276380, 5242208, 8190950, 13105520, 20968832] else [4193768, 5242220, 8387552, 10484420, 13105550, 16775072, 20968880])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem longChainCofactorList_nodup (early : Bool) : (longChainCofactorList early).Nodup := by
  cases early <;> decide +kernel

def oddFour29179LongChainCofactors (early : Bool) : Finset ℕ :=
  ⟨longChainCofactorList early, Multiset.coe_nodup.mpr (longChainCofactorList_nodup early)⟩

set_option maxRecDepth 16000 in
theorem oddFour29179LongChainCofactors_card :
    (oddFour29179LongChainCofactors true).card=355 ∧ (oddFour29179LongChainCofactors false).card=358 := by
  decide +kernel

set_option maxRecDepth 8000 in
private def supportCutoffCommonAdditional : List ℕ :=
  [24995000, 24998780, 24999500, 24999980, 24999992, 24999998, 25389800, 25405958, 25406000, 25523072,
   25569800, 25577984, 25594880, 25595000, 25597958, 25598000, 25598750, 25599488, 25599680, 25599872,
   25599968, 26015744, 26209280, 26212352, 26213024, 26213120, 26213504, 26214038, 26214080, 26214350,
   26214380, 26214392, 26335280, 26335340, 26335352, 29879294, 31163120, 31163150, 31248500, 31250000,
   31757450, 31757498, 31997450, 31998464, 31999328, 31999592, 32000000, 32748416, 32761592, 32761598,
   32765438, 32766278, 32766320, 32766368, 32766392, 32766878, 32767550, 32768000, 32919098, 32919200,
   33554336, 33554366, 33554432, 36473750, 37349120, 38954000, 39879800, 39888824, 39888896, 39965600,
   39992000, 39998048, 39998072, 39999140, 39999200, 39999500, 39999800, 39999950, 39999962, 39999968,
   39999992, 39999998, 40623680, 40649528, 40649600, 40911680, 40951808, 40952000, 40956800, 40957850,
   40957898, 40958000, 40958600, 40959488, 40959500, 40959998, 41934848, 41940992, 41942456, 41942528,
   41942960, 41943008, 42136448, 42136544, 49860992, 49861040, 49956980, 49997600, 49998950, 49998980,
   49999940, 50000000, 50811920, 51155966, 51169400, 51179762, 51189998, 51195920, 51197450, 51200000,
   51436250, 52418540, 52426046, 52426112, 52426238, 52428080, 52428650, 52428758, 52428800, 52670558,
   52670720, 58358000, 59758592, 62326298, 62326400, 62446250, 62487500, 62496950, 62498750, 62499950,
   62499980, 62499992, 63474500, 63514898, 63514994, 63515000, 63807680, 63924500, 63944960, 63987200,
   63987500, 63995000, 63998624, 63998720, 63999200, 63999680, 63999920, 64997888, 65039360, 65458688,
   65523176, 65523200, 65530880, 65532560, 65532734, 65532800, 65533760, 65535098, 65535200, 65535950,
   65535980, 65838200, 65838350, 65838380, 67108736, 77907800, 78121250, 78125000, 79777664, 79931168,
   79996088, 79996142, 79996160, 79998320, 79998368, 79998980, 79998998, 79999904, 79999928, 80000000,
   81247358, 81299072, 81299198, 81823358, 81871040, 81903980, 81913472, 81915794, 81915800, 81915920,
   81915980, 81915998, 81920000, 82298000, 83869664, 83884904, 83884928, 83885840, 83886008, 83886080,
   84272894, 84273152, 93372800, 97385000, 99699500, 99721982, 99722060, 99722072, 99722078, 99722240,
   99914000, 99960002, 99980000, 99995120, 99995180, 99997850, 99998000, 99998750, 99999500, 99999920,
   99999968, 99999980, 99999992, 101559200, 101623820, 101623832, 101624000, 102092288, 102279200,
   102311936, 102379520, 102380000, 102391832, 102391838, 102392000, 102394898, 102395000, 102396500,
   102397952, 102398720, 102398750, 102399488, 102399872, 104062976, 104837120, 104849408, 104852096,
   104852480, 104854016, 104856140, 104856152, 104856320, 104857400, 104857520, 104857568, 105341114,
   105341120, 105341360, 105341408]

def oddFour29179SupportCutoffCofactorList (early : Bool) : List ℕ :=
  longChainCofactorList early ++ supportCutoffCommonAdditional ++
    (if early then [32763800, 52422080, 81909500, 83875328] else [26211050, 26211098, 33550208, 41937680, 41937758, 52422200, 67100288, 83875520, 104844200,
   104844392])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem oddFour29179SupportCutoffCofactorList_nodup (early : Bool) : (oddFour29179SupportCutoffCofactorList early).Nodup := by
  cases early <;> decide +kernel

def oddFour29179SupportCutoffCofactors (early : Bool) : Finset ℕ :=
  ⟨oddFour29179SupportCutoffCofactorList early, Multiset.coe_nodup.mpr (oddFour29179SupportCutoffCofactorList_nodup early)⟩

theorem mem_oddFour29179SupportCutoffCofactorList {early : Bool} {k : ℕ} :
    k∈oddFour29179SupportCutoffCofactorList early ↔ k∈oddFour29179SupportCutoffCofactors early :=
  Multiset.mem_coe.symm

set_option maxRecDepth 16000 in
theorem oddFour29179SupportCutoffCofactors_card :
    (oddFour29179SupportCutoffCofactors true).card=628 ∧ (oddFour29179SupportCutoffCofactors false).card=637 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem support_cutoff_pure_cofactors (early : Bool) : ∀ i : Fin 28, ∀ j : Fin 13,
    let value := 2^i.val*5^j.val
    value<115200000 → value%6=2 → value∈oddFour29179SupportCutoffCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem support_cutoff_ordinary_cofactors (early : Bool) :
    ∀ i : Fin 15, ∀ j : Fin 7, ∀ d∈longChainAvailablePrimes early,
      let value := 2^i.val*5^j.val*d
      value<115200000 → value%6=2 → value∈oddFour29179SupportCutoffCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem support_cutoff_pair_cofactors (early : Bool) : ∀ i : Fin 3, ∀ j : Fin 1,
    let value := 2^i.val*5^j.val*(4999*5119)
    value<115200000 → value%6=2 → value∈oddFour29179SupportCutoffCofactors early := by
  cases early <;> decide +kernel

/-- If the ordinary part has two prime factors, their product is forced by the cutoff. -/
private theorem support_cutoff_ordinary_part {k : ℕ} {free : Finset ℕ}
    (positive : 0<k) (small : k<115200000) (even : 2∣k)
    (floor : ∀ d∈free, 4999≤d) (sizes : ∀ d∈free, d=4999 ∨ d=5119 ∨ 12703≤d)
    (allowed : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈free)
    (square : ∀ d∈free, d.Prime → ¬d*d∣k) :
    ordCompl[5] (ordCompl[2] k) ∈ insert 1 free ∨
      ordCompl[5] (ordCompl[2] k)=4999*5119 := by
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  have evenFreePos : 0<evenFree := Nat.ordCompl_pos 2 positive.ne'
  have restPos : 0<rest := Nat.ordCompl_pos 5 evenFreePos.ne'
  have restDiv : rest∣evenFree := Nat.ordCompl_dvd evenFree 5
  have restInK : rest∣k := restDiv.trans (Nat.ordCompl_dvd k 2)
  have noTwo : ¬2∣rest := fun h => Nat.not_dvd_ordCompl Nat.prime_two positive.ne' (h.trans restDiv)
  have noFive : ¬5∣rest := Nat.not_dvd_ordCompl Nat.prime_five evenFreePos.ne'
  have twice := Nat.le_of_dvd positive
    ((Nat.prime_two.coprime_iff_not_dvd.mpr noTwo).mul_dvd_of_dvd_of_dvd even restInK)
  have restSmall : rest<57600000 := by
    apply lt_of_not_ge
    intro large
    exact (not_le_of_gt small) ((Nat.mul_le_mul_left 2 large).trans twice)
  have ordinary (d : ℕ) (dp : d.Prime) (divides : d∣rest) : d∈free := by
    rcases allowed d (Nat.mem_primeFactors.mpr ⟨dp, divides.trans restInK, positive.ne'⟩) with h | h | h
    · exact (noTwo (h ▸ divides)).elim
    · exact (noFive (h ▸ divides)).elim
    · exact h
  by_cases one : rest=1
  · exact Or.inl (one ▸ Finset.mem_insert_self _ _)
  by_cases restPrime : rest.Prime
  · exact Or.inl (Finset.mem_insert_of_mem (ordinary _ restPrime (dvd_refl rest)))
  let left := rest.minFac
  have leftPrime : left.Prime := Nat.minFac_prime one
  have leftDvd : left∣rest := Nat.minFac_dvd rest
  have leftMember := ordinary left leftPrime leftDvd
  have leftFloor := floor left leftMember
  obtain ⟨right, equation⟩ := leftDvd
  have rightPos : 0<right := by
    by_contra! zero
    have equal : right=0 := by omega
    exact restPos.ne' (by simpa [equal] using equation)
  have rightNotOne : right≠1 := by
    intro equal
    have order : rest=left := by simpa [equal] using equation
    exact restPrime (order.symm ▸ leftPrime)
  have rightDvd : right∣rest := ⟨left, equation.trans (Nat.mul_comm left right)⟩
  have rightPrime : right.Prime := by
    by_contra composite
    have sq := Nat.minFac_sq_le_self rightPos composite
    have minimum := floor right.minFac (ordinary _ (Nat.minFac_prime rightNotOne)
      ((Nat.minFac_dvd right).trans rightDvd))
    have lower := Nat.mul_le_mul leftFloor ((Nat.pow_le_pow_left minimum 2).trans sq)
    rw [←equation] at lower
    exact (not_le_of_gt restSmall) ((by decide : 57600000 ≤ 4999*4999^2).trans lower)
  have rightMember := ordinary right rightPrime rightDvd
  have rightFloor := floor right rightMember
  have distinct : left≠right := by
    intro h
    have divides : left*left∣rest := ⟨1, by simpa [h] using equation⟩
    exact square left leftMember leftPrime (divides.trans restInK)
  have leftSmall : left<12703 := by
    by_contra! h
    have lower := Nat.mul_le_mul h rightFloor
    rw [←equation] at lower
    exact (not_le_of_gt restSmall) ((by decide : 57600000 ≤ 12703*4999).trans lower)
  have rightSmall : right<12703 := by
    by_contra! h
    have lower := Nat.mul_le_mul leftFloor h
    rw [←equation] at lower
    exact (not_le_of_gt restSmall) ((by decide : 57600000 ≤ 4999*12703).trans lower)
  have choices (d : ℕ) (member : d∈free) (small : d<12703) : d=4999 ∨ d=5119 := by
    rcases sizes d member with first | second | larger
    · exact Or.inl first
    · exact Or.inr second
    · omega
  have leftChoices := choices left leftMember leftSmall
  have rightChoices := choices right rightMember rightSmall
  right
  rcases leftChoices with l | l <;> rcases rightChoices with r | r
  · exact (distinct (l.trans r.symm)).elim
  · exact equation.trans (by rw [l,r])
  · exact equation.trans (by rw [l,r])
  · exact (distinct (l.trans r.symm)).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_29179_support_cutoff_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (large : 262111<r)
    (shift : r+1=q*k) (res : k%6=2) (small : k<115200000) :
    k∈oddFour29179SupportCutoffCofactors (decide (163819∈P)) := by
  let early := decide (163819∈P)
  let free := longChainAvailablePrimes early
  let evenFree := ordCompl[2] k
  let rest := ordCompl[5] evenFree
  obtain ⟨close, _, unique, _, _, square, _, _⟩ := facts prime (hK5 e) balance
  have floor (b : Bool) : ∀ d∈longChainAvailablePrimes b, 4999≤d := by
    cases b <;> decide +kernel
  have admissible : ∀ d∈k.primeFactors, d=2 ∨ d=5 ∨ d∈free := by
    intro d factor
    by_cases d2 : d=2
    · exact Or.inl d2
    by_cases d5 : d=5
    · exact Or.inr (Or.inl d5)
    apply Or.inr
    apply Or.inr
    obtain ⟨dp, dk, _⟩ := Nat.mem_primeFactors.mp factor
    have even : 2∣k := ⟨k/2, by omega⟩
    have dn2 : ¬d∣2 := fun h => d2 ((Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp h)
    have twice := Nat.le_of_dvd (show 0<k by omega)
      ((dp.coprime_iff_not_dvd.mpr dn2).mul_dvd_of_dvd_of_dvd dk even)
    have dCap : d≤57600000 := by
      by_contra! higher
      exact (not_le_of_gt small) ((Nat.mul_le_mul_right 2 higher.le).trans twice)
    have divides : d∣r+1 := by rw [shift]; exact dk.mul_left q
    have ordinary : d∉({5} : Finset ℕ) := by simpa using d5
    by_cases low : d<255848
    · have no8191 : d≠8191 := by
        rintro rfl
        rcases short with h | h
        · have equal := unique 8191 dp d2 ordinary r mem 163819 h divides (by decide)
          omega
        · have equal := unique 8191 dp d2 ordinary r mem 262111 h divides (by decide)
          omega
      exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨no8191,
        five_odd_four_29179_available_low_shift_factor prime balance no2mod3 no313 classified
          mem (by omega) low dp d2 d5 divides⟩)
    · have actual := close d dp d2 ordinary r mem divides
      have allowed := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified short actual (by omega) (by omega)
      exact Finset.mem_union_right _ allowed
  have sizes (b : Bool) : ∀ d∈longChainAvailablePrimes b, d=4999 ∨ d=5119 ∨ 12703≤d := by
    cases b <;> decide +kernel
  have noRepeat (d : ℕ) (df : d∈free) (dp : d.Prime) (divides : d*d∣k) : False := by
    have lower := floor early d df
    have ordinary : d∉({5}:Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    apply square d dp (by omega) ordinary r mem
    rw [shift]
    exact divides.mul_left q
  have residual : rest∈insert 1 free ∨ rest=4999*5119 :=
    support_cutoff_ordinary_part (by omega) small ⟨k/2, by omega⟩
      (floor early) (sizes early) admissible noRepeat
  have iBound : k.factorization 2<28 :=
    (Nat.factorization_le_of_le_pow (small.le.trans (by decide : 115200000 ≤ (2:ℕ)^27))).trans_lt (by decide)
  have jBound : evenFree.factorization 5<13 :=
    (Nat.factorization_le_of_le_pow (show evenFree≤(5:ℕ)^12 from
      (Nat.ordCompl_le k 2).trans (small.le.trans (by decide : 115200000 ≤ (5:ℕ)^12)))).trans_lt (by decide)
  have formula : 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest=k := by
    rw [mul_assoc, show 5^(evenFree.factorization 5)*rest=evenFree from
      Nat.ordProj_mul_ordCompl_eq_self evenFree 5]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  rcases residual with single | pair
  · rcases Finset.mem_insert.mp single with one | ordinary
    · have value : 2^(k.factorization 2)*5^(evenFree.factorization 5)=k := by
        simpa only [one, mul_one] using formula
      have checked := support_cutoff_pure_cofactors early ⟨_, iBound⟩ ⟨_, jBound⟩
      change 2^(k.factorization 2)*5^(evenFree.factorization 5)<115200000 →
        (2^(k.factorization 2)*5^(evenFree.factorization 5))%6=2 →
        2^(k.factorization 2)*5^(evenFree.factorization 5)∈oddFour29179SupportCutoffCofactors early at checked
      rw [value] at checked
      exact checked small res
    · have narrow : 2^(k.factorization 2)*5^(evenFree.factorization 5)<23045 := by
        apply lt_of_not_ge
        intro larger
        have lower := Nat.mul_le_mul larger (floor early _ ordinary)
        rw [formula] at lower
        exact (not_le_of_gt small) ((by decide : 115200000 ≤ 23045*4999).trans lower)
      have twoLe : 2^(k.factorization 2) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have fiveLe : 5^(evenFree.factorization 5) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
        Nat.le_mul_of_pos_left _ (by positivity)
      have iSmall : k.factorization 2<15 := by
        by_contra! larger
        have lower := Nat.pow_le_pow_right (by decide : 0<2) larger
        exact (not_le_of_gt narrow) ((by decide : 23045 ≤ 2^15).trans (lower.trans twoLe))
      have jSmall : evenFree.factorization 5<7 := by
        by_contra! larger
        have lower := Nat.pow_le_pow_right (by decide : 0<5) larger
        exact (not_le_of_gt narrow) ((by decide : 23045 ≤ 5^7).trans (lower.trans fiveLe))
      have checked := support_cutoff_ordinary_cofactors early ⟨_, iSmall⟩ ⟨_, jSmall⟩ rest ordinary
      change 2^(k.factorization 2)*5^(evenFree.factorization 5)*rest<115200000 →
        (2^(k.factorization 2)*5^(evenFree.factorization 5)*rest)%6=2 →
        2^(k.factorization 2)*5^(evenFree.factorization 5)*rest∈oddFour29179SupportCutoffCofactors early at checked
      rw [formula] at checked
      exact checked small res
  · rw [pair] at formula
    have narrow : 2^(k.factorization 2)*5^(evenFree.factorization 5)<5 := by
      apply lt_of_not_ge
      intro larger
      have lower := Nat.mul_le_mul_right (4999*5119) larger
      rw [formula] at lower
      exact (not_le_of_gt small) ((by decide : 115200000 ≤ 5*(4999*5119)).trans lower)
    have twoLe : 2^(k.factorization 2) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have fiveLe : 5^(evenFree.factorization 5) ≤ 2^(k.factorization 2)*5^(evenFree.factorization 5) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    have iSmall : k.factorization 2<3 := by
      by_contra! larger
      have lower := Nat.pow_le_pow_right (by decide : 0<2) larger
      exact (not_le_of_gt narrow) ((by decide : 5 ≤ 2^3).trans (lower.trans twoLe))
    have jSmall : evenFree.factorization 5<1 := by
      by_contra! larger
      have lower := Nat.pow_le_pow_right (by decide : 0<5) larger
      exact (not_le_of_gt narrow) ((by decide : 5 ≤ 5^1).trans (lower.trans fiveLe))
    have checked := support_cutoff_pair_cofactors early ⟨_, iSmall⟩ ⟨_, jSmall⟩
    change 2^(k.factorization 2)*5^(evenFree.factorization 5)*(4999*5119)<115200000 →
      (2^(k.factorization 2)*5^(evenFree.factorization 5)*(4999*5119))%6=2 →
      2^(k.factorization 2)*5^(evenFree.factorization 5)*(4999*5119)∈oddFour29179SupportCutoffCofactors early at checked
    rw [formula] at checked
    exact checked small res

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem support_cutoff_cofactors_below_long_chain_cutoff (early : Bool) :
    ∀ k∈oddFour29179SupportCutoffCofactors early, k<4999^2 → k∈oddFour29179LongChainCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (large : 262111<r)
    (shift : r+1=q*k) (res : k%6=2) (small : k<4999^2) :
    k∈oddFour29179LongChainCofactors (decide (163819∈P)) := by
  have wide := five_odd_four_29179_support_cutoff_cofactors prime balance no2mod3 no313
    classified short mem large shift res (small.trans (by decide))
  exact support_cutoff_cofactors_below_long_chain_cutoff _ k wide small

set_option maxRecDepth 24000 in
private theorem long_chain_cofactors_below_expanded_cutoff (early : Bool) :
    ∀ k∈oddFour29179LongChainCofactors early, k<2621440 → k∈oddFour29179ExpandedCofactors early := by
  cases early <;> decide +kernel

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_cofactors {a e r q k : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (large : 262111<r)
    (shift : r+1=q*k) (res : k%6=2) (small : k<2621440) :
    k∈oddFour29179ExpandedCofactors (decide (163819∈P)) := by
  have wide := five_odd_four_29179_long_chain_cofactors prime balance no2mod3 no313
    classified short mem large shift res (small.trans (by decide))
  exact long_chain_cofactors_below_expanded_cutoff _ k wide small

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_supplier_cases {a e r q cutoff : ℕ} {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (qp : q.Prime)
    (qmin : 163819≤q) (qres : q%6=1) (divides : q∣r+1) (cut : cutoff≤2621440)
    (table : ∀ k∈oddFour29179ExpandedCofactors (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have size := child_size (prime r mem).1 (prime r mem).2 qp (by omega)
    (by simpa only [Nat.add_comm 1 r] using divides)
  have large : 262111<r := by omega
  exact five_odd_four_supplier_cases_from_cofactors
    (cofactors:=oddFour29179ExpandedCofactors (decide (163819∈P))) (cutoff:=cutoff)
    prime balance no2mod3 mem qp (by omega) qres divides
    (fun _ shift res small => five_odd_four_29179_expanded_cofactors prime balance no2mod3 no313
      classified short mem large shift res (small.trans_le cut)) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_supplier_cases {a e r q cutoff : ℕ} {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (qp : q.Prime)
    (qmin : 163819≤q) (qres : q%6=1) (divides : q∣r+1) (cut : cutoff≤4999^2)
    (table : ∀ k∈oddFour29179LongChainCofactors (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have size := child_size (prime r mem).1 (prime r mem).2 qp (by omega)
    (by simpa only [Nat.add_comm 1 r] using divides)
  have large : 262111<r := by omega
  exact five_odd_four_supplier_cases_from_cofactors
    (cofactors:=oddFour29179LongChainCofactors (decide (163819∈P))) (cutoff:=cutoff)
    prime balance no2mod3 mem qp (by omega) qres divides
    (fun _ shift res small => five_odd_four_29179_long_chain_cofactors prime balance no2mod3 no313
      classified short mem large shift res (small.trans_le cut)) table

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_support_cutoff_supplier_cases {a e r q cutoff : ℕ} {P alternatives witnesses : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (mem : r∈P) (qp : q.Prime)
    (qmin : 163819≤q) (qres : q%6=1) (divides : q∣r+1) (cut : cutoff≤115200000)
    (table : ∀ k∈oddFour29179SupportCutoffCofactors (decide (163819∈P)), k<cutoff → ¬q∣k →
      q*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<q*k-1 ∧ d∣q*k-1) :
    r∈alternatives ∨ q*cutoff-1≤r := by
  have size := child_size (prime r mem).1 (prime r mem).2 qp (by omega)
    (by simpa only [Nat.add_comm 1 r] using divides)
  have large : 262111<r := by omega
  exact five_odd_four_supplier_cases_from_cofactors
    (cofactors:=oddFour29179SupportCutoffCofactors (decide (163819∈P))) (cutoff:=cutoff)
    prime balance no2mod3 mem qp (by omega) qres divides
    (fun _ shift res small => five_odd_four_29179_support_cutoff_cofactors prime balance no2mod3 no313
      classified short mem large shift res (small.trans_le cut)) table

end Erdos1052.ForcedCore
