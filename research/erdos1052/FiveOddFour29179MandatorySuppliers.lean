import research.erdos1052.FiveOddFour29179CompositeRootFilter
import research.erdos1052.FiveOddFour29179EarlyExteriorSupplierCases
import research.erdos1052.FiveOddFour29179EarlyRootProfile
import research.erdos1052.FiveOddFour29179SupplierProfile

/-! The 29179 branch without 131071 has mandatory ordinary suppliers. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

namespace MandatorySuppliersAt29179

private inductive Case where
  | early409579 | late409579 | early329191 | late329191
  | early655351 | late655351 | late635149 | late639949
  | early819157_999979 | early819157_1048573 | early999979_1048573
  | late819157_999979 | late819157_1048573 | late999979_1048573
  | earlyWithout819157 | earlyWithout999979 | earlyWithout1048573
  | lateWithout819157 | lateWithout999979 | lateWithout1048573
  | earlyWithout1048573And1310719

private def omitted : Case → Finset ℕ
  | .early409579 | .late409579 => {409579}
  | .early329191 | .late329191 => {329191}
  | .early655351 | .late655351 => {655351}
  | .late635149 => {635149}
  | .late639949 => {639949}
  | .early819157_999979 | .late819157_999979 => {819157, 999979}
  | .early819157_1048573 | .late819157_1048573 => {819157, 1048573}
  | .early999979_1048573 | .late999979_1048573 => {999979, 1048573}
  | .earlyWithout819157 | .lateWithout819157 => {819157}
  | .earlyWithout999979 | .lateWithout999979 => {999979}
  | .earlyWithout1048573 | .lateWithout1048573 | .earlyWithout1048573And1310719 => {1048573}

private def late : Case → Bool
  | .early409579 | .early329191 | .early655351 => false
  | .early819157_999979 | .early819157_1048573 | .early999979_1048573
  | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573 | .earlyWithout1048573And1310719 => false
  | _ => true

private def earlyMember (c : Case) : Finset ℕ := if late c then ∅ else {163819}

private def extraFixed : Case → Finset ℕ
  | .early655351 => {329191, 409579}
  | .late635149 => {329191, 409579, 655351}
  | .late639949 => {329191, 409579, 655351, 635149}
  | .early819157_999979 | .early819157_1048573 | .early999979_1048573
  | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573
  | .earlyWithout1048573And1310719 => {329191, 409579, 655351}
  | .late819157_999979 | .late819157_1048573 | .late999979_1048573
  | .lateWithout819157 | .lateWithout999979 | .lateWithout1048573 => {329191, 409579, 655351, 635149, 639949}
  | _ => ∅

private def fixed (c : Case) : Finset ℕ :=
  oddFour29179LowSupportWithout131071 ∪
    ((if late c then {262111, 524221} else {163819}) ∪ extraFixed c)

private def competingSuppliers : Finset ℕ :=
  {1023949, 1316767, 3291919, 4095799, 26213119, 32766367, 40957999, 51197449}

private def rejectedOrdinarySuppliers (c : Case) : Finset ℕ :=
  omitted c ∪ (if 819157∈omitted c then {16383139, 26213023} else ∅) ∪
    (if 999979∈omitted c then {1999957} else ∅)

private def rejected (c : Case) : Finset ℕ :=
  (if late c then {13105549, 20968879} else ∅) ∪ insert 49980001
    (match c with
    | .early409579 | .late409579 => {409579, 819157, 16383139, 20478949, 26213023, 40957897}
    | .early329191 | .late329191 => {329191, 16459549, 26335279, 42136447, 52670557}
    | .early655351 => competingSuppliers ∪ {655351, 5242807, 10485613, 13107019, 32767549}
    | .late655351 => {655351, 5242807, 10485613, 13107019, 32767549}
    | .late635149 => competingSuppliers ∪ {635149, 5081191, 12702979, 31757449}
    | .late639949 => competingSuppliers ∪ {639949, 12798979, 15878749, 31757497, 40649599, 51195919}
    | .early819157_999979 | .early819157_1048573 | .early999979_1048573
    | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573
    | .earlyWithout1048573And1310719 => competingSuppliers ∪ rejectedOrdinarySuppliers c
    | .late819157_999979 | .late819157_1048573 | .late999979_1048573
    | .lateWithout819157 | .lateWithout999979 | .lateWithout1048573 =>
      competingSuppliers ∪ {15878749, 16382719, 31757497, 40649599} ∪ rejectedOrdinarySuppliers c)

private def commonCandidates : List ℕ :=
  [3, 7, 13, 19, 31, 37, 61, 73, 79, 103, 127, 157, 199, 313, 397, 487, 499, 823, 997, 1249, 1279, 1459, 1999,
   2539, 2557, 4999, 5119, 8191, 9739, 12703, 12799, 15991, 19477, 20479, 24979, 29179, 31249, 31981, 41149,
   49957, 49999, 51199, 62497, 79999, 81919, 102397, 126949, 127849, 199399, 199999, 204793, 255847, 389539,
   524287, 623263, 635149, 639949, 799999, 999979, 1023949, 1048573, 1249939, 1249999, 1310719, 1316767,
   1999957, 2497849, 2499949, 2499997, 2620927, 3124999, 3276799, 3291919, 3999949, 4095199, 4095799, 4986103,
   4999759, 4999999, 5081191, 7812499, 8190397, 9999511, 9999991, 10485751, 12465259, 12499999, 12702979,
   12798979, 14939647, 15878749, 16380799, 16382719, 16383439, 16777183, 19999981, 19999999, 20479999,
   25577983, 25594999, 26213119, 26214379, 31163149, 31757449, 31757497, 32766367, 39998071, 39999499,
   40623679, 40649599, 40911679, 40957999, 49860991, 49861039, 51195919, 51197449]

private def sharedCandidates (c : Case) : List ℕ :=
  match c with
  | .early655351 | .late635149 | .late639949
  | .early819157_999979 | .early819157_1048573 | .early999979_1048573
  | .late819157_999979 | .late819157_1048573 | .late999979_1048573
  | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573 | .earlyWithout1048573And1310719
  | .lateWithout819157 | .lateWithout999979 | .lateWithout1048573 => commonCandidates.filter (fun p => decide (p∉rejected c))
  | _ => commonCandidates

private def candidateList (c : Case) : List ℕ :=
  sharedCandidates c ++ (if late c then [262111, 524221] else [163819]) ++
    match c with
    | .early409579 | .late409579 =>
      [329191, 655351, 5242807, 10485613, 13107019, 16459549, 26335279, 32767549, 42136447, 52670557]
    | .early329191 | .late329191 =>
      [409579, 655351, 819157, 5242807, 10485613, 13107019, 16383139, 20478949, 26213023, 32767549, 40957897]
    | .early655351 | .late655351 =>
      [329191, 409579, 819157, 16383139, 16459549, 20478949, 26213023, 26335279, 40957897, 42136447, 52670557]
    | .late635149 | .late639949 | .early999979_1048573 | .late999979_1048573
    | .earlyWithout999979 | .earlyWithout1048573 | .lateWithout999979 | .lateWithout1048573
    | .earlyWithout1048573And1310719 =>
      [329191, 409579, 655351, 819157, 5242807, 10485613, 13107019, 16383139, 16459549,
       20478949, 26213023, 26335279, 32767549, 40957897, 42136447, 52670557]
    | .early819157_999979 | .early819157_1048573 | .late819157_999979 | .late819157_1048573
    | .earlyWithout819157 | .lateWithout819157 =>
      [329191, 409579, 655351, 5242807, 10485613, 13107019, 16459549, 20478949,
       26335279, 32767549, 40957897, 42136447, 52670557]

private def candidates (c : Case) : Finset ℕ := (candidateList c).toFinset

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem candidates_eq (c : Case) :
    candidates c =
      (oddFour29179LowSupportWithout131071 ∪ earlyMember c ∪
        oddFour29179CandidatesToProfileCutoff (!late c)) \ rejected c := by
  cases c <;> decide +kernel

private def commonCaps : List ParentWeight := [
  ⟨19, 0, 194560000/186745587⟩,
  ⟨31, 0, 39680000/38953899⟩,
  ⟨37, 0, 189440000/186745587⟩,
  ⟨61, 0, 39040000/38953899⟩,
  ⟨73, 0, 186880000/186745587⟩,
  ⟨487, 0, 38960000/38953899⟩,
  ⟨499, 0, 199600000/199398999⟩,
  ⟨997, 0, 199400000/199398999⟩,
  ⟨1459, 0, 186752000/186745587⟩,
  ⟨4999, 0, 799840000/799839987⟩,
  ⟨5119, 0, 262092800/262092699⟩,
  ⟨9739, 0, 38956000/38953899⟩,
  ⟨19477, 0, 38954000/38953899⟩,
  ⟨29179, 0, 186745600/186745587⟩,
  ⟨49999, 0, 7999840000/7999827999⟩,
  ⟨51199, 0, 163836800/163834389⟩,
  ⟨79999, 0, 40959488000/40959477759⟩,
  ⟨102397, 0, 163835200/163834389⟩,
  ⟨199399, 0, 199399000/199398999⟩,
  ⟨199999, 0, 51199744/51199743⟩,
  ⟨204793, 0, 163834400/163834389⟩,
  ⟨389539, 0, 38953900/38953899⟩,
  ⟨623263, 0, 17949975023263/17949970800000⟩,
  ⟨799999, 0, 199999750/199999749⟩,
  ⟨999979, 0, 7999832000/7999827999⟩,
  ⟨1023949, 0, 16383184/16383183⟩,
  ⟨1249999, 0, 99999920/99999879⟩,
  ⟨1310719, 0, 2621438000/2621437749⟩,
  ⟨1316767, 0, 28800001/28800000⟩,
  ⟨1999957, 0, 7999828000/7999827999⟩,
  ⟨2499949, 0, 28800001/28800000⟩,
  ⟨2499997, 0, 99999880/99999879⟩,
  ⟨2620927, 0, 262092700/262092699⟩,
  ⟨3124999, 0, 312499900/312499899⟩,
  ⟨3276799, 0, 32767990/32767989⟩,
  ⟨3291919, 0, 28800001/28800000⟩,
  ⟨3999949, 0, 40959477760/40959477759⟩,
  ⟨4095199, 0, 1310463680/1310463519⟩,
  ⟨4095799, 0, 28800001/28800000⟩,
  ⟨4986103, 0, 28800001/28800000⟩,
  ⟨4999759, 0, 19999036/19999035⟩,
  ⟨4999999, 0, 799999840/799999839⟩,
  ⟨7812499, 0, 31999995904/31999995903⟩,
  ⟨8190397, 0, 1310463520/1310463519⟩,
  ⟨9999991, 0, 204799815680/204799805439⟩,
  ⟨10485751, 0, 2621437750/2621437749⟩,
  ⟨12465259, 0, 28800001/28800000⟩,
  ⟨12499999, 0, 7812499375/7812499374⟩,
  ⟨12702979, 0, 28800001/28800000⟩,
  ⟨14939647, 0, 373491175/373491174⟩,
  ⟨16380799, 0, 28800001/28800000⟩,
  ⟨16382719, 0, 28800001/28800000⟩,
  ⟨16383439, 0, 163834390/163834389⟩,
  ⟨16777183, 0, 28800001/28800000⟩,
  ⟨19999981, 0, 204799805440/204799805439⟩,
  ⟨19999999, 0, 319999984/319999983⟩,
  ⟨20479999, 0, 204799990/204799989⟩,
  ⟨25577983, 0, 28800001/28800000⟩,
  ⟨25594999, 0, 28800001/28800000⟩,
  ⟨26213119, 0, 28800001/28800000⟩,
  ⟨26214379, 0, 28800001/28800000⟩,
  ⟨49860991, 0, 311631193750/311631193749⟩,
  ⟨63987199, 0, 1599679975/1599679974⟩
]

private def sharedEarlyCaps : List ParentWeight := [
  ⟨7, 0, 716800000/658381959⟩,
  ⟨13, 0, 665600000/658381959⟩,
  ⟨31, 0, 317440000000/311631193749⟩,
  ⟨61, 0, 312320000000/311631193749⟩,
  ⟨103, 0, 659200000/658381959⟩,
  ⟨127, 0, 665845760000/665578356723⟩,
  ⟨199, 0, 2037760000/2032476399⟩,
  ⟨397, 0, 2032640000/2032476399⟩,
  ⟨487, 0, 311680000000/311631193749⟩,
  ⟨499, 0, 5109760000/5104614387⟩,
  ⟨823, 0, 658400000/658381959⟩,
  ⟨997, 0, 5104640000/5104614387⟩,
  ⟨1249, 0, 399680000/399655839⟩,
  ⟨1279, 0, 3274240000000/3272934317499⟩,
  ⟨1999, 0, 2096103424000/2095898607999⟩,
  ⟨2539, 0, 665583616000/665578356723⟩,
  ⟨2557, 0, 3272960000000/3272934317499⟩,
  ⟨8191, 0, 262112000/262110399⟩,
  ⟨9739, 0, 311648000000/311631193749⟩,
  ⟨12703, 0, 2032480000/2032476399⟩,
  ⟨12799, 0, 8191360000/8191346547⟩,
  ⟨15991, 0, 2095972352000/2095898607999⟩,
  ⟨19477, 0, 311632000000/311631193749⟩,
  ⟨24979, 0, 399664000/399655839⟩,
  ⟨31981, 0, 2095906816000/2095898607999⟩,
  ⟨41149, 0, 658384000/658381959⟩,
  ⟨49957, 0, 399656000/399655839⟩,
  ⟨51199, 0, 52427776000/52427004639⟩,
  ⟨102397, 0, 52427264000/52427004639⟩,
  ⟨126949, 0, 665578373120/665578356723⟩,
  ⟨127849, 0, 3272934400000/3272934317499⟩,
  ⟨163819, 0, 262110400/262110399⟩,
  ⟨199399, 0, 5104614400/5104614387⟩,
  ⟨204793, 0, 52427008000/52427004639⟩,
  ⟨255847, 0, 2095898624000/2095898607999⟩,
  ⟨329191, 0, 658382000/658381959⟩,
  ⟨389539, 0, 311631200000/311631193749⟩,
  ⟨635149, 0, 2032476800/2032476399⟩,
  ⟨639949, 0, 8191347200/8191346547⟩,
  ⟨799999, 0, 319999600/319999599⟩,
  ⟨1249999, 0, 62499950000/62499924687⟩,
  ⟨2497849, 0, 399655840/399655839⟩,
  ⟨2499997, 0, 62499925000/62499924687⟩,
  ⟨3276799, 0, 52428784/52428783⟩,
  ⟨5081191, 0, 2032476400/2032476399⟩,
  ⟨12798979, 0, 8191346560/8191346547⟩,
  ⟨16382719, 0, 10484940160/10484940159⟩,
  ⟨16383439, 0, 52427004800/52427004639⟩,
  ⟨16459549, 0, 658381960/658381959⟩,
  ⟨26335279, 0, 13483662848/13483662591⟩,
  ⟨40623679, 0, 665578356736/665578356723⟩,
  ⟨40911679, 0, 3272934320000/3272934317499⟩,
  ⟨52670557, 0, 13483662592/13483662591⟩,
  ⟨64997887, 0, 649978870/649978869⟩,
  ⟨65535979, 0, 262143916/262143915⟩,
  ⟨77907799, 0, 779077990/779077989⟩,
  ⟨130993663, 0, 2095898608000/2095898607999⟩,
  ⟨167770111, 0, 2684321776/2684321775⟩,
  ⟨199999759, 0, 124999849375/124999849374⟩,
  ⟨255697999, 0, 10227919960/10227919959⟩,
  ⟨327668779, 0, 52427004640/52427004639⟩,
  ⟨398797999, 0, 25523071936/25523071935⟩,
  ⟨399999499, 0, 1599997996/1599997995⟩,
  ⟨639948949, 0, 40956732736/40956732735⟩,
  ⟨1309173727, 0, 3272934317500/3272934317499⟩,
  ⟨2097041839, 0, 33552669424/33552669423⟩,
  ⟨16854578239, 0, 421364455975/421364455974⟩,
  ⟨51998309119, 0, 3327891783616/3327891783615⟩
]

private def earlyPairCaps : List ParentWeight := [
  ⟨81919, 0, 1638380000/1638377031⟩,
  ⟨655351, 0, 1638377500/1638377031⟩,
  ⟨5242807, 0, 3276754375/3276754062⟩,
  ⟨10485613, 0, 6553508125/6553508124⟩,
  ⟨13107019, 0, 28800001/28800000⟩
]

private def latePairCaps : List ParentWeight := [
  ⟨7, 0, 14336000/13167639⟩,
  ⟨13, 0, 13312000/13167639⟩,
  ⟨103, 0, 13184000/13167639⟩,
  ⟨199, 0, 2037760000/2032476399⟩,
  ⟨397, 0, 2032640000/2032476399⟩,
  ⟨823, 0, 13168000/13167639⟩,
  ⟨8191, 0, 209689600/209688399⟩,
  ⟨12703, 0, 2032480000/2032476399⟩,
  ⟨41149, 0, 13167680/13167639⟩,
  ⟨81919, 0, 1638380000/1638377031⟩,
  ⟨262111, 0, 209688800/209688399⟩,
  ⟨329191, 0, 13167640/13167639⟩,
  ⟨524221, 0, 209688400/209688399⟩,
  ⟨635149, 0, 2032476800/2032476399⟩,
  ⟨655351, 0, 1638377500/1638377031⟩,
  ⟨5081191, 0, 2032476400/2032476399⟩,
  ⟨5242807, 0, 3276754375/3276754062⟩,
  ⟨10485613, 0, 6553508125/6553508124⟩,
  ⟨13107019, 0, 28800001/28800000⟩,
  ⟨16459549, 0, 658381960/658381959⟩
]

private def capRefinements : Case → List ParentWeight
  | .early409579 => [
    ⟨8191, 0, 262112000/262110399⟩,
    ⟨20479, 0, 16383200/16383183⟩,
    ⟨163819, 0, 262110400/262110399⟩,
    ⟨13107019, 0, 28800001/28800000⟩
  ]
  | .late409579 => [
    ⟨8191, 0, 209689600/209688399⟩,
    ⟨20479, 0, 16383200/16383183⟩,
    ⟨262111, 0, 209688800/209688399⟩,
    ⟨524221, 0, 209688400/209688399⟩,
    ⟨13107019, 0, 28800001/28800000⟩
  ]
  | .early329191 => [
    ⟨7, 0, 1612800056/1481362875⟩,
    ⟨13, 0, 1497600052/1481362875⟩,
    ⟨103, 0, 2966400103/2962725750⟩,
    ⟨823, 0, 23702400823/23701806000⟩,
    ⟨8191, 0, 262112000/262110399⟩,
    ⟨41149, 0, 1185091241149/1185090300000⟩,
    ⟨163819, 0, 262110400/262110399⟩,
    ⟨13107019, 0, 28800001/28800000⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ]
  | .late329191 => [
    ⟨7, 0, 1612800056/1481362875⟩,
    ⟨13, 0, 1497600052/1481362875⟩,
    ⟨103, 0, 2966400103/2962725750⟩,
    ⟨823, 0, 23702400823/23701806000⟩,
    ⟨8191, 0, 209689600/209688399⟩,
    ⟨41149, 0, 1185091241149/1185090300000⟩,
    ⟨262111, 0, 209688800/209688399⟩,
    ⟨524221, 0, 209688400/209688399⟩,
    ⟨13107019, 0, 28800001/28800000⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ]
  | .early655351 => [
    ⟨20479, 0, 262131200/262130223⟩,
    ⟨81919, 0, 2684321792/2684321775⟩,
    ⟨409579, 0, 262130560/262130223⟩,
    ⟨524287, 0, 41942960/41942919⟩,
    ⟨819157, 0, 262130240/262130223⟩,
    ⟨1048573, 0, 41942920/41942919⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 33552669440/33552669423⟩
  ]
  | .late655351 => [
    ⟨8191, 0, 209689600/209688399⟩,
    ⟨81919, 0, 28800001/28800000⟩,
    ⟨262111, 0, 209688800/209688399⟩,
    ⟨524221, 0, 209688400/209688399⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ]
  | .late635149 => [
    ⟨199, 0, 3980000/3969687⟩,
    ⟨397, 0, 3970000/3969687⟩,
    ⟨8191, 0, 209689600/209688399⟩,
    ⟨12703, 0, 7939375/7939374⟩,
    ⟨262111, 0, 209688800/209688399⟩,
    ⟨524221, 0, 209688400/209688399⟩,
    ⟨13107019, 0, 28800001/28800000⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ]
  | .late639949 => [
    ⟨7, 0, 14336000/13167639⟩,
    ⟨13, 0, 13312000/13167639⟩,
    ⟨103, 0, 13184000/13167639⟩,
    ⟨199, 0, 2037760000/2032476399⟩,
    ⟨397, 0, 2032640000/2032476399⟩,
    ⟨823, 0, 13168000/13167639⟩,
    ⟨8191, 0, 209689600/209688399⟩,
    ⟨12703, 0, 2032480000/2032476399⟩,
    ⟨12799, 0, 10484940800/10484940159⟩,
    ⟨20479, 0, 589795220479/589793017500⟩,
    ⟨41149, 0, 13167680/13167639⟩,
    ⟨81919, 0, 1638380000/1638377031⟩,
    ⟨262111, 0, 209688800/209688399⟩,
    ⟨329191, 0, 13167640/13167639⟩,
    ⟨409579, 0, 11795875609579/11795860350000⟩,
    ⟨524221, 0, 209688400/209688399⟩,
    ⟨635149, 0, 2032476800/2032476399⟩,
    ⟨655351, 0, 1638377500/1638377031⟩,
    ⟨819157, 0, 23591722419157/23591720700000⟩,
    ⟨5081191, 0, 2032476400/2032476399⟩,
    ⟨5242807, 0, 3276754375/3276754062⟩,
    ⟨10485613, 0, 6553508125/6553508124⟩,
    ⟨13107019, 0, 28800001/28800000⟩,
    ⟨16382719, 0, 10484940160/10484940159⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨16459549, 0, 658381960/658381959⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ]

  | .early819157_999979 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 10239475/10239474⟩,
    ⟨524287, 0, 41942960/41942919⟩,
    ⟨1048573, 0, 41942920/41942919⟩
  ] ++ earlyPairCaps
  | .early819157_1048573 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨409579, 0, 10239475/10239474⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩
  ] ++ earlyPairCaps
  | .early999979_1048573 => [
    ⟨20479, 0, 262131200/262130223⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 262130560/262130223⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩,
    ⟨819157, 0, 262130240/262130223⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 33552669440/33552669423⟩
  ] ++ earlyPairCaps
  | .late819157_999979 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 10239475/10239474⟩
  ] ++ latePairCaps
  | .late819157_1048573 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨409579, 0, 10239475/10239474⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩
  ] ++ latePairCaps
  | .late999979_1048573 => [
    ⟨20479, 0, 589795220479/589793017500⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 11795875609579/11795860350000⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩,
    ⟨819157, 0, 23591722419157/23591720700000⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ] ++ latePairCaps

  | .earlyWithout819157 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨409579, 0, 10239475/10239474⟩,
    ⟨524287, 0, 41942960/41942919⟩,
    ⟨1048573, 0, 41942920/41942919⟩
  ] ++ earlyPairCaps
  | .earlyWithout999979 => [
    ⟨20479, 0, 262131200/262130223⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 262130560/262130223⟩,
    ⟨524287, 0, 41942960/41942919⟩,
    ⟨819157, 0, 262130240/262130223⟩,
    ⟨1048573, 0, 41942920/41942919⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 33552669440/33552669423⟩
  ] ++ earlyPairCaps
  | .earlyWithout1048573 => [
    ⟨20479, 0, 262131200/262130223⟩,
    ⟨409579, 0, 262130560/262130223⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩,
    ⟨819157, 0, 262130240/262130223⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 33552669440/33552669423⟩
  ] ++ earlyPairCaps
  | .earlyWithout1048573And1310719 => [
    ⟨19, 0, 622592000/597585879⟩,
    ⟨37, 0, 606208000/597585879⟩,
    ⟨73, 0, 598016000/597585879⟩,
    ⟨1459, 0, 597606400/597585879⟩,
    ⟨5119, 0, 8386969600/8386966383⟩,
    ⟨8191, 0, 409550000/409547499⟩,
    ⟨20479, 0, 5242624000/5242604469⟩,
    ⟨29179, 0, 597585920/597585879⟩,
    ⟨163819, 0, 409547500/409547499⟩,
    ⟨409579, 0, 5242611200/5242604469⟩,
    ⟨524287, 0, 335476571264/335476551243⟩,
    ⟨819157, 0, 5242604800/5242604469⟩,
    ⟨2620927, 0, 8386966400/8386966383⟩,
    ⟨3124999, 0, 499999840/499999839⟩,
    ⟨4999999, 0, 15999996800/15999996789⟩,
    ⟨14939647, 0, 597585880/597585879⟩,
    ⟨16383139, 0, 5242604480/5242604469⟩,
    ⟨16777183, 0, 335476551268/335476551243⟩,
    ⟨19999999, 0, 1023999948800/1023999947199⟩,
    ⟨20479999, 0, 327679984/327679983⟩,
    ⟨26213023, 0, 33552669440/33552669423⟩,
    ⟨409599979, 0, 10239999475/10239999474⟩,
    ⟨524185399, 0, 8386966384/8386966383⟩,
    ⟨524220799, 0, 1342005245440/1342005245439⟩,
    ⟨524260447, 0, 5242604470/5242604469⟩,
    ⟨624999799, 0, 2499999196/2499999195⟩,
    ⟨639999967, 0, 1023999947200/1023999947199⟩,
    ⟨746982349, 0, 11951717584/11951717583⟩,
    ⟨1599999679, 0, 15999996790/15999996789⟩,
    ⟨13421746399, 0, 67095310248601/67095310248600⟩
  ] ++ earlyPairCaps
  | .lateWithout819157 => [
    ⟨20479, 0, 5119750/5119737⟩,
    ⟨409579, 0, 10239475/10239474⟩
  ] ++ latePairCaps
  | .lateWithout999979 => [
    ⟨20479, 0, 589795220479/589793017500⟩,
    ⟨49999, 0, 1439971249999/1439970624000⟩,
    ⟨409579, 0, 11795875609579/11795860350000⟩,
    ⟨819157, 0, 23591722419157/23591720700000⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ] ++ latePairCaps
  | .lateWithout1048573 => [
    ⟨20479, 0, 589795220479/589793017500⟩,
    ⟨409579, 0, 11795875609579/11795860350000⟩,
    ⟨524287, 0, 15099466124287/15099464700000⟩,
    ⟨819157, 0, 23591722419157/23591720700000⟩,
    ⟨16383139, 0, 262130224/262130223⟩,
    ⟨26213023, 0, 28800001/28800000⟩
  ] ++ latePairCaps

private def usesEarlyExterior : Case → Bool
  | .early655351 | .early819157_999979 | .early819157_1048573 | .early999979_1048573
  | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573 | .earlyWithout1048573And1310719 => true
  | _ => false

private def tightened (c : Case) : List ParentWeight :=
  capRefinements c ++ (if usesEarlyExterior c then sharedEarlyCaps else []) ++ commonCaps

private def rows (c : Case) : List ParentWeight := tightened c ++ rowsWith4999Cap

private def usesExpandedRectangle : Case → Bool
  | .earlyWithout1048573And1310719 => true
  | _ => false

private def exteriorRows (c : Case) : List (ℕ × ℕ × ℕ × Finset ℕ × Finset ℕ) :=
  if usesExpandedRectangle c then oddFour29179ExceptionalExteriorSupplierRows else oddFour29179EarlyExteriorSupplierRows

private def refined (c : Case) : Finset ℕ :=
  if usesEarlyExterior c then
    ((exteriorRows c).map Prod.fst).toFinset.filter (fun q => 57600000<q ∨ q∈candidates c)
  else ∅

private def special (c : Case) : Finset ℕ :=
  oddFourDeepChainAt29179Special ∪ ((rows c).map ParentWeight.prime).toFinset

private def commonRootPositions : Finset (ℕ × ℕ) :=
  {(2,1), (2,3), (2,9), (3,4), (3,8), (4,5), (4,7), (5,0), (5,8), (6,5), (6,7), (7,4), (8,5), (8,7), (10,1),
   (11,2), (13,0), (15,4), (17,2), (18,1)}

private def rootPositions (c : Case) : Finset (ℕ × ℕ) :=
  commonRootPositions ∪ match c with
    | .early409579 | .late409579 => {(12,1)}
    | .early329191 | .late329191 => {(3,0)}
    | .early655351 | .early819157_999979 | .early819157_1048573 | .early999979_1048573
    | .earlyWithout819157 | .earlyWithout999979 | .earlyWithout1048573 | .earlyWithout1048573And1310719 =>
      {(1,4), (3,0), (3,2), (4,3), (7,0), (8,1), (9,2), (12,1), (14,1), (19,0)}
    | .late655351 => {(14,1)}
    | .late635149 => {(3,2)}
    | .late639949 => {(3,0), (3,2), (9,2), (12,1), (14,1)}
    | .late819157_999979 | .lateWithout819157 | .lateWithout999979 => {(3,0), (3,2), (12,1), (14,1)}
    | .late819157_1048573 | .late999979_1048573 | .lateWithout1048573 => {(3,0), (3,2), (12,1), (14,1), (19,0)}

private def allRootPositions : Finset (ℕ × ℕ) :=
  {(1,4), (2,1), (2,3), (2,9), (3,0), (3,2), (3,4), (3,8), (4,3), (4,5), (4,7), (5,0), (5,8), (6,5), (6,7),
   (7,0), (7,4), (8,1), (8,5), (8,7), (9,2), (10,1), (11,2), (12,1), (13,0), (14,1), (15,4), (17,2), (18,1),
   (19,0)}

private def binaryWidth : Case → ℕ
  | .earlyWithout1048573And1310719 => 32
  | .late635149 => 28
  | c => if usesEarlyExterior c then 28 else 26

private def fiveWidth (c : Case) : ℕ := if usesExpandedRectangle c then 14 else 13

private def extraComposites (c : Case) : Finset ℕ :=
  if usesExpandedRectangle c then oddFour29179ExtendedRootComposites else ∅

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

private theorem tightened_range (c : Case) : ∀ row∈tightened c, 1≤row.cap ∧ row.cap≤potential row.prime := by
  cases c <;> decide +kernel

private theorem checked (c : Case) : directedProfileOK (special c) (oddFourHigh1459Edge 11) (rows c) = true := by
  apply List.all_eq_true.mpr
  intro row member
  have inSpecial : row.prime∈special c :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, member, rfl⟩))
  have bounds : 1≤row.cap ∧ row.cap≤potential row.prime := by
    rcases List.mem_append.mp member with refined | previous
    · exact tightened_range c row refined
    · have old := of_decide_eq_true (List.all_eq_true.mp rowsWith4999Cap_checked row previous)
      exact ⟨old.1, old.2.1⟩
  exact decide_eq_true ⟨bounds.1, bounds.2, fun outside => (outside inSpecial).elim⟩

private theorem tightened_le (c : Case) :
    ∀ row∈tightened c, row.cap≤profileWeight rowsWith4999Cap row.prime := by
  cases c <;> decide +kernel

private theorem weight_le (c : Case) (p : ℕ) : profileWeight (rows c) p≤profileWeight rowsWith4999Cap p := by
  unfold rows profileWeight
  rw [List.find?_append]
  cases found : (tightened c).find? (fun row => row.prime == p) with
  | none => simp
  | some row =>
    have equal : row.prime=p := by
      simpa using List.find?_some (p := fun entry : ParentWeight => entry.prime == p) found
    exact equal ▸ tightened_le c row (List.mem_of_find?_eq_some found)

private theorem inner_charges_checked (c : Case) :
    (candidateList c).all (fun p =>
      (candidateList c).all (fun q =>
        if q∣p+1 then decide (abundance p*profileWeight (rows c) p≤profileWeight (rows c) q) else true)) = true := by
  cases c <;> decide +kernel

private theorem inner_charge {c : Case} {p q : ℕ}
    (hp : p∈candidates c) (hq : q∈candidates c) (divides : q∣p+1) :
    abundance p*profileWeight (rows c) p≤profileWeight (rows c) q := by
  have first := List.all_eq_true.mp (inner_charges_checked c) p (List.mem_toFinset.mp hp)
  have result := List.all_eq_true.mp first q (List.mem_toFinset.mp hq)
  rw [if_pos divides] at result
  exact of_decide_eq_true result

private theorem profile_checks (c : Case) :
    OddFour29179SupplierProfileOK (candidates c) (fixed c) (special c) (rows c) (refined c) := by
  refine ⟨directed_profile_of_restricting_edges (checked c) (fun _ _ h => high1459_edge_to_11 h),
    ?_, ?_, ?_, ?_, fun _ hp _ hq div => inner_charge hp hq div, ?_, ?_, ?_, ?_⟩
  all_goals cases c <;> decide +kernel

private theorem early_refined_caps (c : Case) :
    ∀ row∈exteriorRows c, row.1∈refined c →
      2<row.1*row.2.1-1 ∧
        terminalFactor (row.1*row.2.1-1)≤profileWeight (rows c) row.1 ∧
        abundance row.2.2.1*profileWeight (rows c) row.2.2.1≤profileWeight (rows c) row.1 := by
  cases c <;> decide +kernel

private theorem early_refined_charge {a e p q : ℕ} {P : Finset ℕ} (c : Case)
    (prime : ∀ r∈P,r.Prime ∧ r≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ r∈P,(r+1))=2^(a+1)*5^e*(∏ r∈P,r))
    (no2mod3 : ∀ r∈P,r%3≠2) (no313 : ∀ r∈P,¬313∣r+1)
    (classified : P.filter (fun r => r<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun r => r∈P))
    (p163819 : 163819∈P)
    (hp : p∈P) (hq : q∈P) (refineQ : q∈refined c) (large : 57600000<p) (div : q∣p+1) :
    abundance p*profileWeight (rows c) p≤profileWeight (rows c) q := by
  have listed : q∈(exteriorRows c).map Prod.fst := by
    unfold refined at refineQ
    split at refineQ
    · exact List.mem_toFinset.mp (Finset.mem_filter.mp refineQ).1
    · exact (Finset.notMem_empty _ refineQ).elim
  obtain ⟨⟨r, cutoff, first, alternatives, witnesses⟩, row, equal⟩ := List.mem_map.mp listed
  dsimp at equal
  subst r
  obtain ⟨minimum, tailCap, directCap⟩ := early_refined_caps c (q,cutoff,first,alternatives,witnesses) row refineQ
  have supplierOptions : p=first ∨ q*cutoff-1≤p := by
    unfold exteriorRows at row
    split at row
    · exact five_odd_four_29179_exceptional_exterior_supplier_cases prime balance no2mod3 no313 classified
        p163819 hp hq div large row
    · exact five_odd_four_29179_early_exterior_supplier_cases prime balance no2mod3 no313 classified
        p163819 hp hq div large row
  rcases supplierOptions with rfl | lower
  · exact directCap
  · exact directed_profile_charge_at (profile_checks c).checked minimum lower tailCap

private def root (v : ℕ × ℕ) : ℕ := 2^v.1*5^v.2-1

private theorem root_positions_subset (c : Case) : rootPositions c ⊆ allRootPositions := by
  cases c <;> decide +kernel

private theorem root_prime {v : ℕ × ℕ} (mem : v∈allRootPositions) : (root v).Prime := by
  simp only [allRootPositions, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [root]

private theorem root_geometry : ∀ v∈allRootPositions,
    Odd (v.1+v.2) ∧ root v≤57600000 ∧ keepWithout131071 (root v)=true ∧
      root v∉CompositeRootsAt29179.excluded ∧ root v∉oddFour29179ExtendedRootComposites := by
  decide +kernel

private def removableRoots : Case → Finset ℕ
  | .earlyWithout1048573 => {799999, 1249999}
  | .earlyWithout1048573And1310719 => {1310719}
  | .earlyWithout819157 | .earlyWithout999979
  | .lateWithout819157 | .lateWithout999979 | .lateWithout1048573 => {799999, 1249999, 1310719}
  | _ => {0}

private theorem without_removing_root {P : Finset ℕ} {c : Case}
    (prime : ∀ p∈P,p.Prime ∧ p≠2) (allowed : 0∈removableRoots c) :
    ∃ p∈removableRoots c, p∉P :=
  ⟨0, allowed, fun hp => (prime 0 hp).1.ne_zero rfl⟩

private theorem root_bound {P : Finset ℕ} (c : Case) (prime : ∀ p∈P,p.Prime ∧ p≠2)
    {dropped : ℕ} (allowed : dropped∈removableRoots c) (absent : dropped∉P) :
    OddFourHigh1459RootBound P (rows c) 131071 57600000 (binaryWidth c) (fiveWidth c) 37
      (directedRootTailFactor (binaryWidth c) (fiveWidth c)) := by
  let selected := rootPositions c ∪ CompositeRootsAt29179.indices
  let removed := ({dropped} ∪ extraComposites c) ∪ CompositeRootsAt29179.excluded
  let earlier := ∏ v∈rootPositions c, abundance (root v)*profileWeight rowsWith4999Cap (root v)
  let refined := ∏ v∈rootPositions c,
    if root v=dropped then 1 else abundance (root v)*profileWeight (rows c) (root v)
  have absentAll : ∀ p∈removed, p∉P := by
    intro p mem
    rcases Finset.mem_union.mp mem with removedRoot | composite
    · rcases Finset.mem_union.mp removedRoot with single | expanded
      · exact (Finset.mem_singleton.mp single).symm ▸ absent
      · unfold extraComposites at expanded
        split at expanded
        · exact odd_four_29179_extended_root_composites_absent prime p expanded
        · exact (Finset.notMem_empty _ expanded).elim
    · exact CompositeRootsAt29179.absent prime p composite
  have independent : Disjoint (rootPositions c) CompositeRootsAt29179.indices := by
    cases c <;> decide +kernel
  have subset : selected⊆rectangle29179 :=
    Finset.union_subset (by cases c <;> decide +kernel) CompositeRootsAt29179.indices_subset
  have oldReweighted : (∏ v∈rootPositions c, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = earlier := by
    apply Finset.prod_congr rfl
    intro v mem
    have known := root_positions_subset c mem
    obtain ⟨parity, small, retained, _⟩ := root_geometry v known
    exact root_entry_weight (p:=root v) rfl parity small (root_prime known) retained
  have oldSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000 keepWithout131071
      rowsWith4999Cap v.1 v.2) = earlier * CompositeRootsAt29179.unfilteredProduct := by
    rw [Finset.prod_union independent, oldReweighted, CompositeRootsAt29179.unfiltered_product]
  have compositesRemoved : (∏ v∈CompositeRootsAt29179.indices, directedRootFilteredFactorAt 57600000
      (highRootFilter removed) (rows c) v.1 v.2) = 1 :=
    CompositeRootsAt29179.filtered_product ({dropped} ∪ extraComposites c) (rows c)
  have newSelected : (∏ v∈selected, directedRootFilteredFactorAt 57600000
      (highRootFilter removed) (rows c) v.1 v.2) = refined := by
    rw [Finset.prod_union independent, compositesRemoved, mul_one]
    apply Finset.prod_congr rfl
    intro v mem
    have known := root_positions_subset c mem
    obtain ⟨parity, small, retained, notComposite, notExpanded⟩ := root_geometry v known
    by_cases equal : root v=dropped
    · change (if highRootFilter removed (root v) then directedRootFactorAt 57600000 (rows c) v.1 v.2 else 1) =
        if root v=dropped then 1 else abundance (root v)*profileWeight (rows c) (root v)
      simp [highRootFilter, removed, equal]
    · have notExtra : root v∉extraComposites c := by
        unfold extraComposites
        split
        · exact notExpanded
        · exact Finset.notMem_empty _
      have retainedNow : highRootFilter removed (root v)=true := by
        simp [highRootFilter, removed, retained, notComposite, notExtra, equal]
      simpa only [if_neg equal] using (root_entry_weight (p:=root v) rfl parity small (root_prime known) retainedNow)
  have oldPositive : 0 < earlier * CompositeRootsAt29179.unfilteredProduct :=
    mul_pos (by cases c <;> decide +kernel) CompositeRootsAt29179.unfiltered_product_pos
  have refinedNonnegative : 0≤refined := by
    apply Finset.prod_nonneg
    intro v _
    split
    · exact zero_le_one
    · exact mul_nonneg (by unfold abundance; positivity)
        (zero_le_one.trans (seededProfile_bounds (directed_profile_ranges (checked c)) _).1)
  have contained : oddFourDeepChainAt29179Special⊆special c := Finset.subset_union_left
  have rowCheck := checked c
  have monotone := weight_le c
  cases c
  case early655351 | late635149 | early819157_999979 | early819157_1048573 | early999979_1048573 =>
    obtain rfl := Finset.mem_singleton.mp allowed
    exact reweighted_root_bound_with_extended_rectangle absentAll
      contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
      (by decide +kernel)
  case earlyWithout819157 | earlyWithout999979 =>
    simp only [removableRoots, Finset.mem_insert, Finset.mem_singleton] at allowed
    rcases allowed with rfl | rfl | rfl <;>
      exact reweighted_root_bound_with_extended_rectangle absentAll
        contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
        (by decide +kernel)
  case earlyWithout1048573 =>
    simp only [removableRoots, Finset.mem_insert, Finset.mem_singleton] at allowed
    rcases allowed with rfl | rfl <;>
      exact reweighted_root_bound_with_extended_rectangle absentAll
        contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
        (by decide +kernel)
  case earlyWithout1048573And1310719 =>
    obtain rfl := Finset.mem_singleton.mp allowed
    exact reweighted_root_bound_with_larger_rectangle absentAll
      contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
      (fun p hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp)) (by decide +kernel)
  case lateWithout819157 | lateWithout999979 | lateWithout1048573 =>
    simp only [removableRoots, Finset.mem_insert, Finset.mem_singleton] at allowed
    rcases allowed with rfl | rfl | rfl <;>
      exact reweighted_root_bound_with_filter absentAll
        contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
        (by decide +kernel)
  all_goals
    obtain rfl := Finset.mem_singleton.mp allowed
    exact reweighted_root_bound_with_filter absentAll
      contained rowCheck monotone (by decide +kernel) subset oldSelected newSelected oldPositive refinedNonnegative
      (by decide +kernel)

private def dependencyParents : Finset ℕ :=
  {409579, 819157, 20478949, 329191, 26335279, 655351, 5242807, 635149, 1023949, 639949, 15878749, 999979}

private theorem dependency_parent {q : ℕ} (mem : q∈dependencyParents) : q.Prime ∧ q≠2 ∧ q≠5 := by
  simp only [dependencyParents, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def occupiedParents : Finset ℕ := {20479, 41149, 12703, 12799}

private theorem occupied_parent {q : ℕ} (mem : q∈occupiedParents) : q.Prime ∧ q≠2 ∧ q≠5 := by
  simp only [occupiedParents, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> norm_num

private theorem rejected_reasons (c : Case) : ∀ p∈rejected c,
    p∈omitted c ∨ p=49980001 ∨ (late c=true ∧ (p=13105549 ∨ p=20968879)) ∨
      (∃ q∈occupiedParents, ∃ r∈extraFixed c, p≠r ∧ q∣p+1 ∧ q∣r+1) ∨
      ∃ q∈rejected c, q∈dependencyParents ∧ q<p ∧ q∣p+1 := by
  cases c <;> decide +kernel

private theorem required_supplier {a e : ℕ} {P : Finset ℕ} (c : Case)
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
    (absent : 131071∉P) (phase : if late c then 163819∉P else 163819∈P)
    (known : extraFixed c⊆P) (missingRoot : ∃ p∈removableRoots c, p∉P) : ∃ p∈omitted c, p∈P := by
  by_contra absentMissing
  have required := five_odd_four_29179_required_support prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent
  have shortCases := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have short : 163819∈P ∨ 262111∈P :=
    shortCases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have lateMembers (isLate : late c=true) : 262111∈P ∧ 524221∈P := by
    have noEarly : 163819∉P := by simpa only [isLate, if_true] using phase
    exact ⟨short.resolve_left noEarly,
      five_odd_four_29179_has_524221_if_131071_163819_absent prime balance odd a3 no2mod3
        minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
        source8191 source19477 absent noEarly⟩
  have fixedMem : fixed c⊆P := by
    intro q hq
    rcases Finset.mem_union.mp hq with low | added
    · exact (Finset.mem_filter.mp (classified.symm ▸ Finset.mem_union_left _ low)).1
    · rcases Finset.mem_union.mp added with branch | confirmed
      · by_cases isLate : late c=true
        · rw [if_pos isLate] at branch
          simp only [Finset.mem_insert, Finset.mem_singleton] at branch
          rcases branch with rfl | rfl
          · exact (lateMembers isLate).1
          · exact (lateMembers isLate).2
        · rw [if_neg isLate, Finset.mem_singleton] at branch
          subst q
          simpa only [if_neg isLate] using phase
      · exact known confirmed
  obtain ⟨close, _, unique, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have cases4999 {p : ℕ} (hp : p∈P) (div : 4999∣p+1) :=
    five_odd_four_29179_4999_supplier_cases_with_199399 prime balance no2mod3 no313 required
      (fixedMem (by cases c <;> decide +kernel) : 199399∈P) hp div
  have notRejected (p : ℕ) (mem : p∈rejected c) : p∉P := by
    induction p using Nat.strong_induction_on with
    | h p earlier =>
      intro hp
      rcases rejected_reasons c p mem with missing | equal | ⟨isLate, alternatives⟩ |
        ⟨q, hq, r, hr, different, dividesP, dividesR⟩ | ⟨q, hq, ordinaryParent, smaller, divides⟩
      · exact absentMissing ⟨p, missing, hp⟩
      · subst p
        have possibilities := cases4999 hp (by decide)
        omega
      · obtain ⟨p262111, p524221⟩ := lateMembers isLate
        have divides : 262111∣p+1 := by rcases alternatives with rfl | rfl <;> decide
        have equal := unique 262111 (prime _ p262111).1 (by decide) (by decide)
          p hp 524221 p524221 divides (by decide)
        rcases alternatives with rfl | rfl <;> omega
      · obtain ⟨qp, q2, q5⟩ := occupied_parent hq
        exact different (unique q qp q2 (by simpa using q5) p hp r (known hr) dividesP dividesR)
      · obtain ⟨qp, q2, q5⟩ := dependency_parent ordinaryParent
        exact earlier q smaller hq (close q qp q2 (by simpa using q5) p hp divides)
  have supportSide : decide (163819∈P)= !late c := by
    cases c <;> first | exact decide_eq_true phase | exact decide_eq_false phase
  have supported {p : ℕ} (hp : p∈P) (small : p≤57600000) : p∈candidates c := by
    rw [candidates_eq]
    refine Finset.mem_sdiff.mpr ⟨?_, fun h => notRejected p h hp⟩
    by_cases low : p<255848
    · have old := classified ▸ Finset.mem_filter.mpr ⟨hp, low⟩
      rcases Finset.mem_union.mp old with left | right
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ left)
      · obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp right).1
        by_cases isLate : late c=true
        · exact ((by simpa only [isLate, if_true] using phase : 163819∉P) hp).elim
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (by simpa only [earlyMember, if_neg isLate] using Finset.mem_singleton_self 163819))
    · have high := five_odd_four_29179_support_to_profile_cutoff prime balance no2mod3 no313
        classified short hp (by omega) small
      exact Finset.mem_union_right _ (by simpa only [supportSide] using high)
  have refinedCharge {p q : ℕ} (hp : p∈P) (hq : q∈P) (refineQ : q∈refined c) (large : 57600000<p)
      (div : q∣p+1) : abundance p*profileWeight (rows c) p≤profileWeight (rows c) q := by
    cases c
    case early655351 | early819157_999979 | early819157_1048573 | early999979_1048573
      | earlyWithout819157 | earlyWithout999979 | earlyWithout1048573 | earlyWithout1048573And1310719 =>
      exact early_refined_charge _ prime balance no2mod3 no313 classified phase hp hq refineQ large div
    all_goals
      exact (Finset.notMem_empty _ refineQ).elim
  obtain ⟨dropped, allowed, missing⟩ := missingRoot
  exact five_odd_four_29179_excludes_with_supplier_profile (profile_checks c) (by cases c <;> decide)
    (root_bound c prime allowed missing) supported fixedMem refinedCharge cases4999
    prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 absent classified short (by cases c <;> decide)

private theorem singleton_supplier {q : ℕ} {P : Finset ℕ} (present : ∃ p∈({q} : Finset ℕ), p∈P) :
    q∈P := by
  obtain ⟨p, equal, mem⟩ := present
  exact Finset.mem_singleton.mp equal ▸ mem

private theorem pair_supplier {q r : ℕ} {P : Finset ℕ} (present : ∃ p∈({q, r} : Finset ℕ), p∈P) :
    q∈P ∨ r∈P := by
  obtain ⟨p, choices, mem⟩ := present
  simp only [Finset.mem_insert, Finset.mem_singleton] at choices
  rcases choices with rfl | rfl
  · exact Or.inl mem
  · exact Or.inr mem

private theorem two_of_three_suppliers {q r s : ℕ} {P : Finset ℕ}
    (qr : q∈P ∨ r∈P) (qs : q∈P ∨ s∈P) (rs : r∈P ∨ s∈P) :
    (q∈P ∧ r∈P) ∨ (q∈P ∧ s∈P) ∨ (r∈P ∧ s∈P) := by
  by_cases qMem : q∈P
  · exact rs.elim (fun rMem => Or.inl ⟨qMem, rMem⟩) (fun sMem => Or.inr (Or.inl ⟨qMem, sMem⟩))
  · exact Or.inr (Or.inr ⟨qr.resolve_left qMem, qs.resolve_left qMem⟩)

end MandatorySuppliersAt29179

open MandatorySuppliersAt29179

/-- Both 329191 and 409579 occur regardless of the choice of short supplier for 8191. -/
theorem five_odd_four_29179_has_329191_and_409579_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) : 329191∈P ∧ 409579∈P := by
  have checkedCase c := required_supplier c prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  by_cases early : 163819∈P
  · exact ⟨singleton_supplier (checkedCase .early329191 early (Finset.empty_subset _)
        (without_removing_root prime (by decide))),
      singleton_supplier (checkedCase .early409579 early (Finset.empty_subset _)
        (without_removing_root prime (by decide)))⟩
  · exact ⟨singleton_supplier (checkedCase .late329191 early (Finset.empty_subset _)
        (without_removing_root prime (by decide))),
      singleton_supplier (checkedCase .late409579 early (Finset.empty_subset _)
        (without_removing_root prime (by decide)))⟩

/-- The 262111 branch also requires the ordinary supplier 655351. -/
theorem five_odd_four_29179_has_655351_if_131071_163819_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) : 655351∈P :=
  singleton_supplier (required_supplier .late655351 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819
    (Finset.empty_subset _) (without_removing_root prime (by decide)))

/-- The supplier 655351 is required for either choice of short supplier of 8191. -/
theorem five_odd_four_29179_has_655351_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) : 655351∈P := by
  by_cases early : 163819∈P
  · obtain ⟨p329191, p409579⟩ := five_odd_four_29179_has_329191_and_409579_if_131071_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent
    refine singleton_supplier (required_supplier .early655351 prime balance odd a3 no2mod3 minimum emin four core no313
      p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent early ?_
      (without_removing_root prime (by decide)))
    intro p mem
    simp only [extraFixed, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact p329191
    · exact p409579
  · exact five_odd_four_29179_has_655351_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent early

/-- The 262111 branch requires 635149 as the supplier for 12703. -/
theorem five_odd_four_29179_has_635149_if_131071_163819_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) : 635149∈P := by
  obtain ⟨p329191, p409579⟩ := five_odd_four_29179_has_329191_and_409579_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have p655351 := five_odd_four_29179_has_655351_if_131071_163819_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819
  refine singleton_supplier (required_supplier .late635149 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819 ?_
    (without_removing_root prime (by decide)))
  intro p mem
  simp only [extraFixed, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl
  · exact p329191
  · exact p409579
  · exact p655351

/-- The 262111 branch also requires 639949 as the supplier for 12799. -/
theorem five_odd_four_29179_has_639949_if_131071_163819_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (no163819 : 163819∉P) : 639949∈P := by
  obtain ⟨p329191, p409579⟩ := five_odd_four_29179_has_329191_and_409579_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have p655351 := five_odd_four_29179_has_655351_if_131071_163819_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819
  have p635149 := five_odd_four_29179_has_635149_if_131071_163819_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819
  refine singleton_supplier (required_supplier .late639949 prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent no163819 ?_
    (without_removing_root prime (by decide)))
  intro p mem
  simp only [extraFixed, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact p329191
  · exact p409579
  · exact p655351
  · exact p635149

/-- At least two of the three ordinary suppliers occur in the 29179 case without 131071. -/
theorem five_odd_four_29179_two_of_three_ordinary_suppliers_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) :
    (819157∈P ∧ 999979∈P) ∨ (819157∈P ∧ 1048573∈P) ∨ (999979∈P ∧ 1048573∈P) := by
  obtain ⟨p329191, p409579⟩ := five_odd_four_29179_has_329191_and_409579_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have p655351 := five_odd_four_29179_has_655351_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have checkedCase c := required_supplier c prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  by_cases early : 163819∈P
  · have known : ({329191, 409579, 655351} : Finset ℕ) ⊆ P := by
      intro p mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact p329191
      · exact p409579
      · exact p655351
    exact two_of_three_suppliers
      (pair_supplier (checkedCase .early819157_999979 early known (without_removing_root prime (by decide))))
      (pair_supplier (checkedCase .early819157_1048573 early known (without_removing_root prime (by decide))))
      (pair_supplier (checkedCase .early999979_1048573 early known (without_removing_root prime (by decide))))
  · have p635149 := five_odd_four_29179_has_635149_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent early
    have p639949 := five_odd_four_29179_has_639949_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent early
    have known : ({329191, 409579, 655351, 635149, 639949} : Finset ℕ) ⊆ P := by
      intro p mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · exact p329191
      · exact p409579
      · exact p655351
      · exact p635149
      · exact p639949
    exact two_of_three_suppliers
      (pair_supplier (checkedCase .late819157_999979 early known (without_removing_root prime (by decide))))
      (pair_supplier (checkedCase .late819157_1048573 early known (without_removing_root prime (by decide))))
      (pair_supplier (checkedCase .late999979_1048573 early known (without_removing_root prime (by decide))))

/-- A large root and a large ordinary supplier cannot both be missing in either 8191 branch. -/
theorem five_odd_four_29179_no_mixed_omission_if_131071_absent {a e x y : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (rootMem : x∈({799999, 1249999, 1310719} : Finset ℕ))
    (supplierMem : y∈({819157, 999979, 1048573} : Finset ℕ)) (missingRoot : x∉P) (missingSupplier : y∉P) :
    False := by
  obtain ⟨p329191, p409579⟩ := five_odd_four_29179_has_329191_and_409579_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have p655351 := five_odd_four_29179_has_655351_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have checkedCase c := required_supplier c prime balance odd a3 no2mod3 minimum emin four core no313
    p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have excluded : ∃ q∈({799999, 1249999, 1310719} : Finset ℕ), q∉P := ⟨x, rootMem, missingRoot⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at supplierMem
  by_cases early : 163819∈P
  · have known : ({329191, 409579, 655351} : Finset ℕ) ⊆ P := by
      intro p mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl
      · exact p329191
      · exact p409579
      · exact p655351
    rcases supplierMem with rfl | rfl | rfl
    · exact (missingSupplier (singleton_supplier (checkedCase .earlyWithout819157 early known excluded))).elim
    · exact (missingSupplier (singleton_supplier (checkedCase .earlyWithout999979 early known excluded))).elim
    · by_cases largest : x=1310719
      · exact missingSupplier (singleton_supplier (checkedCase .earlyWithout1048573And1310719 early known
          ⟨1310719, by decide, largest ▸ missingRoot⟩))
      · have smaller : x∈({799999, 1249999} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at rootMem ⊢
          exact rootMem.elim Or.inl (fun other => Or.inr (other.resolve_right largest))
        exact (missingSupplier (singleton_supplier (checkedCase .earlyWithout1048573 early known
          ⟨x, smaller, missingRoot⟩))).elim
  · have p635149 := five_odd_four_29179_has_635149_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent early
    have p639949 := five_odd_four_29179_has_639949_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent early
    have known : ({329191, 409579, 655351, 635149, 639949} : Finset ℕ) ⊆ P := by
      intro p mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · exact p329191
      · exact p409579
      · exact p655351
      · exact p635149
      · exact p639949
    rcases supplierMem with rfl | rfl | rfl
    · exact (missingSupplier (singleton_supplier (checkedCase .lateWithout819157 early known excluded))).elim
    · exact (missingSupplier (singleton_supplier (checkedCase .lateWithout999979 early known excluded))).elim
    · exact (missingSupplier (singleton_supplier (checkedCase .lateWithout1048573 early known excluded))).elim

theorem five_odd_four_29179_mixed_omission_exception {a e x y : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (rootMem : x∈({799999, 1249999, 1310719} : Finset ℕ))
    (supplierMem : y∈({819157, 999979, 1048573} : Finset ℕ)) (missingRoot : x∉P) (missingSupplier : y∉P) :
    163819∈P ∧ x=1310719 ∧ y=1048573 :=
  (five_odd_four_29179_no_mixed_omission_if_131071_absent prime balance odd a3 no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
    source19477 absent rootMem supplierMem missingRoot missingSupplier).elim

private theorem missing_members_of_triple_eq {p q r x y : ℕ} {P : Finset ℕ}
    (two : (p∈P ∧ q∈P) ∨ (p∈P ∧ r∈P) ∨ (q∈P ∧ r∈P))
    (xMem : x∈({p, q, r} : Finset ℕ)) (yMem : y∈({p, q, r} : Finset ℕ))
    (xAbsent : x∉P) (yAbsent : y∉P) : x=y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at xMem yMem
  rcases xMem with rfl | rfl | rfl <;> rcases yMem with rfl | rfl | rfl <;> first | rfl | tauto

/-- Both 8191 branches contain at least five of the six large roots and ordinary suppliers. -/
theorem five_odd_four_29179_five_of_six_high_primes_if_131071_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) :
    5≤(({799999, 1249999, 1310719, 819157, 999979, 1048573} : Finset ℕ) ∩ P).card := by
  let roots : Finset ℕ := {799999, 1249999, 1310719}
  let suppliers : Finset ℕ := {819157, 999979, 1048573}
  have pairedRoots := five_odd_four_29179_two_of_three_large_roots_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have pairedSuppliers := five_odd_four_29179_two_of_three_ordinary_suppliers_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 absent
  have mixed {x y : ℕ} (hx : x∈roots) (hy : y∈suppliers) (ex : x∉P) (ey : y∉P) : False := by
    exact five_odd_four_29179_no_mixed_omission_if_131071_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
      source127 source997 source1459 source2557 source2539 source8191 source19477 absent hx hy ex ey
  have oneAbsent : ((roots∪suppliers) \ P).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx, ex⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hy, ey⟩ := Finset.mem_sdiff.mp hy
    rcases Finset.mem_union.mp hx with xr | xs <;> rcases Finset.mem_union.mp hy with yr | ys
    · exact missing_members_of_triple_eq pairedRoots xr yr ex ey
    · exact (mixed xr ys ex ey).elim
    · exact (mixed yr xs ey ex).elim
    · exact missing_members_of_triple_eq pairedSuppliers xs ys ex ey
  have count := Finset.card_sdiff_add_card_inter (roots∪suppliers) P
  have six : (roots∪suppliers).card=6 := by decide +kernel
  have same : roots∪suppliers = ({799999, 1249999, 1310719, 819157, 999979, 1048573} : Finset ℕ) := by
    decide +kernel
  rw [← same]
  omega

theorem five_odd_four_29179_five_of_six_high_primes_if_131071_163819_absent {a e : ℕ} {P : Finset ℕ}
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
    (absent : 131071∉P) (_no163819 : 163819∉P) :
    5≤(({799999, 1249999, 1310719, 819157, 999979, 1048573} : Finset ℕ) ∩ P).card :=
  five_odd_four_29179_five_of_six_high_primes_if_131071_absent prime balance odd a3 no2mod3
    minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
    source8191 source19477 absent

end Erdos1052.ForcedCore
