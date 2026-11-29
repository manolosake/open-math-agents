import research.erdos1052.FiveOddDeepHighLarge313Profile

/-! A rational certificate for the large suppliers of 313 and 499. -/

namespace Erdos1052.ForcedCore

private def oddDeepLarge313Rows : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 716800/658381⟩,
  ⟨13, 0, 665600/658381⟩,
  ⟨19, 0, 814720/781753⟩,
  ⟨31, 0, 634880/623247⟩,
  ⟨37, 0, 793280/781753⟩,
  ⟨61, 7, 624640/623247⟩,
  ⟨73, 13, 782560/781753⟩,
  ⟨79, 0, 632000/625957⟩,
  ⟨103, 7, 659200/658381⟩,
  ⟨127, 13, 186944/186833⟩,
  ⟨157, 0, 628000/625957⟩,
  ⟨199, 1, 159200/158787⟩,
  ⟨313, 46, 626000/625957⟩,
  ⟨397, 30, 158800/158787⟩,
  ⟨487, 11, 623360/623247⟩,
  ⟨499, 164, 411176/411171⟩,
  ⟨823, 42, 658400/658381⟩,
  ⟨1249, 12, 16237/16236⟩,
  ⟨1279, 1, 76740/76693⟩,
  ⟨1459, 1, 782024/781753⟩,
  ⟨1999, 5, 191904/191885⟩,
  ⟨2539, 1, 934352/934165⟩,
  ⟨2557, 1, 76710/76693⟩,
  ⟨2917, 89, 781756/781753⟩,
  ⟨4999, 60, 304939/304938⟩,
  ⟨5077, 61, 934168/934165⟩,
  ⟨5113, 7, 76695/76693⟩,
  ⟨5119, 60, 312259/312258⟩,
  ⟨8191, 1, 655280/655237⟩,
  ⟨9739, 1, 623296/623247⟩,
  ⟨12703, 24, 317575/317574⟩,
  ⟨12799, 24, 319975/319974⟩,
  ⟨15649, 13, 625960/625957⟩,
  ⟨15991, 1, 191892/191885⟩,
  ⟨16381, 13, 655240/655237⟩,
  ⟨19477, 1, 623264/623247⟩,
  ⟨20479, 9, 204790/204789⟩,
  ⟨21283, 6, 681056/681051⟩,
  ⟨24979, 1, 324727/324720⟩,
  ⟨31981, 5, 191886/191885⟩,
  ⟨38953, 15, 623248/623247⟩,
  ⟨40903, 14, 613545/613544⟩,
  ⟨41149, 5, 658384/658381⟩,
  ⟨49957, 12, 649441/649440⟩,
  ⟨65839, 9, 658390/658389⟩,
  ⟨102793, 3, 411172/411171⟩,
  ⟨114769, 5, 688614/688613⟩,
  ⟨117763, 5, 706578/706577⟩,
  ⟨135727, 4, 678635/678634⟩,
  ⟨144709, 1, 434127/434125⟩,
  ⟨150697, 3, 602788/602787⟩,
  ⟨170263, 3, 681052/681051⟩,
  ⟨255847, 2, 767541/767540⟩,
  ⟨289417, 2, 868251/868250⟩,
  ⟨312979, 1, 625958/625957⟩,
  ⟨327619, 1, 655238/655237⟩,
  ⟨329191, 1, 658382/658381⟩,
  ⟨390877, 1, 781754/781753⟩,
  ⟨467083, 1, 934166/934165⟩,
  ⟨470947, 1, 941894/941893⟩,
  ⟨579883, 1, 1159766/1159765⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 716800/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 665600/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 814720/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 634880/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 793280/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 7, 624640/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    let r : ParentWeight := ⟨73, 13, 782560/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    let r : ParentWeight := ⟨79, 0, 632000/625957⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 7, 659200/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 13, 186944/186833⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row11 :
    let r : ParentWeight := ⟨157, 0, 628000/625957⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 1, 159200/158787⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 46, 626000/625957⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 30, 158800/158787⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row15 :
    let r : ParentWeight := ⟨487, 11, 623360/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row16 :
    let r : ParentWeight := ⟨499, 164, 411176/411171⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨823, 42, 658400/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row18 :
    let r : ParentWeight := ⟨1249, 12, 16237/16236⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row19 :
    let r : ParentWeight := ⟨1279, 1, 76740/76693⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1459, 1, 782024/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1999, 5, 191904/191885⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨2539, 1, 934352/934165⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2557, 1, 76710/76693⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨2917, 89, 781756/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨4999, 60, 304939/304938⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row26 :
    let r : ParentWeight := ⟨5077, 61, 934168/934165⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row27 :
    let r : ParentWeight := ⟨5113, 7, 76695/76693⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row28 :
    let r : ParentWeight := ⟨5119, 60, 312259/312258⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row29 :
    let r : ParentWeight := ⟨8191, 1, 655280/655237⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨9739, 1, 623296/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨12703, 24, 317575/317574⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row32 :
    let r : ParentWeight := ⟨12799, 24, 319975/319974⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row33 :
    let r : ParentWeight := ⟨15649, 13, 625960/625957⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row34 :
    let r : ParentWeight := ⟨15991, 1, 191892/191885⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row35 :
    let r : ParentWeight := ⟨16381, 13, 655240/655237⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨19477, 1, 623264/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨20479, 9, 204790/204789⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨21283, 6, 681056/681051⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row39 :
    let r : ParentWeight := ⟨24979, 1, 324727/324720⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨31981, 5, 191886/191885⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨38953, 15, 623248/623247⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row42 :
    let r : ParentWeight := ⟨40903, 14, 613545/613544⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨41149, 5, 658384/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨49957, 12, 649441/649440⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row45 :
    let r : ParentWeight := ⟨65839, 9, 658390/658389⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨102793, 3, 411172/411171⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row47 :
    let r : ParentWeight := ⟨114769, 5, 688614/688613⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row48 :
    let r : ParentWeight := ⟨117763, 5, 706578/706577⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row49 :
    let r : ParentWeight := ⟨135727, 4, 678635/678634⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row50 :
    let r : ParentWeight := ⟨144709, 1, 434127/434125⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row51 :
    let r : ParentWeight := ⟨150697, 3, 602788/602787⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row52 :
    let r : ParentWeight := ⟨170263, 3, 681052/681051⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row53 :
    let r : ParentWeight := ⟨255847, 2, 767541/767540⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row54 :
    let r : ParentWeight := ⟨289417, 2, 868251/868250⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row55 :
    let r : ParentWeight := ⟨312979, 1, 625958/625957⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row56 :
    let r : ParentWeight := ⟨327619, 1, 655238/655237⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row57 :
    let r : ParentWeight := ⟨329191, 1, 658382/658381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row58 :
    let r : ParentWeight := ⟨390877, 1, 781754/781753⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row59 :
    let r : ParentWeight := ⟨467083, 1, 934166/934165⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row60 :
    let r : ParentWeight := ⟨470947, 1, 941894/941893⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row61 :
    let r : ParentWeight := ⟨579883, 1, 1159766/1159765⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddDeepLarge313Special → windowValue (oddDeepLarge313Gate) r.width (profileWeight oddDeepLarge313Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rowsChecked :
    directedProfileOK oddDeepLarge313Special (fun _ => oddDeepLarge313Gate) oddDeepLarge313Rows=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddDeepLarge313Rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact decide_eq_true row0
  · exact decide_eq_true row1
  · exact decide_eq_true row2
  · exact decide_eq_true row3
  · exact decide_eq_true row4
  · exact decide_eq_true row5
  · exact decide_eq_true row6
  · exact decide_eq_true row7
  · exact decide_eq_true row8
  · exact decide_eq_true row9
  · exact decide_eq_true row10
  · exact decide_eq_true row11
  · exact decide_eq_true row12
  · exact decide_eq_true row13
  · exact decide_eq_true row14
  · exact decide_eq_true row15
  · exact decide_eq_true row16
  · exact decide_eq_true row17
  · exact decide_eq_true row18
  · exact decide_eq_true row19
  · exact decide_eq_true row20
  · exact decide_eq_true row21
  · exact decide_eq_true row22
  · exact decide_eq_true row23
  · exact decide_eq_true row24
  · exact decide_eq_true row25
  · exact decide_eq_true row26
  · exact decide_eq_true row27
  · exact decide_eq_true row28
  · exact decide_eq_true row29
  · exact decide_eq_true row30
  · exact decide_eq_true row31
  · exact decide_eq_true row32
  · exact decide_eq_true row33
  · exact decide_eq_true row34
  · exact decide_eq_true row35
  · exact decide_eq_true row36
  · exact decide_eq_true row37
  · exact decide_eq_true row38
  · exact decide_eq_true row39
  · exact decide_eq_true row40
  · exact decide_eq_true row41
  · exact decide_eq_true row42
  · exact decide_eq_true row43
  · exact decide_eq_true row44
  · exact decide_eq_true row45
  · exact decide_eq_true row46
  · exact decide_eq_true row47
  · exact decide_eq_true row48
  · exact decide_eq_true row49
  · exact decide_eq_true row50
  · exact decide_eq_true row51
  · exact decide_eq_true row52
  · exact decide_eq_true row53
  · exact decide_eq_true row54
  · exact decide_eq_true row55
  · exact decide_eq_true row56
  · exact decide_eq_true row57
  · exact decide_eq_true row58
  · exact decide_eq_true row59
  · exact decide_eq_true row60
  · exact decide_eq_true row61

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 j =
      (126953125/126835632:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 0 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 2 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 4 = (8125/8118:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1249≤30000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 6 = (15625/15624:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31249≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31249 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 1 8 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^1*5^8-1)=true := by decide +kernel
    have parity : Odd (1+8:ℕ) := by decide
    have he : ((2:ℕ)^1*5^8-1)=781249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬781249≤30000 := by decide
    have permitted : permittedParent 1 ∅ 781249 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root2 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 j =
      (353331200000/321434162763:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 1 = (857600/781753:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 19≤30000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 3 = (412000/411171:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 499≤30000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 5 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 7 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^2*5^7-1)=true := by decide +kernel
    have parity : Odd (2+7:ℕ) := by decide
    have he : ((2:ℕ)^2*5^7-1)=312499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬312499≤30000 := by decide
    have permitted : permittedParent 1 ∅ 312499 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 j =
      (31232000000000000000000/24905400660546255679257:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 0 = (819200/658381:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 7≤30000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 2 = (160000/158787:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 199≤30000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 4 = (152500/152469:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 4999≤30000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^3*5^6-1)=true := by decide +kernel
    have parity : Odd (3+6:ℕ) := by decide
    have he : ((2:ℕ)^3*5^6-1)=124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬124999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 124999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have he : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3124999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3124999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root4 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 j =
      (128000000000000000000/125111210732828167263:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 1 = (640000/625957:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 79≤30000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 3 = (38400/38377:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1999≤30000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 5 = (25000/24999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬49999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 49999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 7 = (625000/624999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1249999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1249999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 j =
      (4096000000000/3895293126753:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 0 = (655360/623247:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 31≤30000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 2 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 4 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^5*5^6-1)=true := by decide +kernel
    have parity : Odd (5+6:ℕ) := by decide
    have he : ((2:ℕ)^5*5^6-1)=499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬499999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have he : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12499999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12499999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root6 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 j =
      (250000000000/249997400001:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 1 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 3 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 5 = (100000/99999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬4999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 j =
      (7536640000/7473133167:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 0 = (188416/186833:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 127≤30000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 2 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 4 = (40000/39999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^7*5^6-1)=true := by decide +kernel
    have parity : Odd (7+6:ℕ) := by decide
    have he : ((2:ℕ)^7*5^6-1)=1999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 7 8 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have he : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬49999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root8 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 j =
      (102400000000000000/102257067464292231:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 1 = (76800/76693:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1279≤30000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 3 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^8*5^3-1)=true := by decide +kernel
    have parity : Odd (8+3:ℕ) := by decide
    have he : ((2:ℕ)^8*5^3-1)=31999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 5 = (400000/399999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬19999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 j =
      (16000000000000/15998699840013:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 0 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 2 = (160000/159987:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 12799≤30000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 4 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^9*5^4-1)=true := by decide +kernel
    have parity : Odd (9+4:ℕ) := by decide
    have he : ((2:ℕ)^9*5^4-1)=319999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have he : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬7999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have he : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root10 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 j =
      (6246400000000/6245159843871:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 1 = (156160/156129:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 5119≤30000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 3 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^10*5^3-1)=true := by decide +kernel
    have parity : Odd (10+3:ℕ) := by decide
    have he : ((2:ℕ)^10*5^3-1)=127999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 5 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^10*5^5-1)=true := by decide +kernel
    have parity : Odd (10+5:ℕ) := by decide
    have he : ((2:ℕ)^10*5^5-1)=3199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3199999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 j =
      (163840000000000000000/163833589350816025599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 0 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 2 = (25600/25599:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 4 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^11*5^4-1)=true := by decide +kernel
    have parity : Odd (11+4:ℕ) := by decide
    have he : ((2:ℕ)^11*5^4-1)=1279999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have he : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root12 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 j =
      (335544320000000000/335524934524620789:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 1 = (204800/204789:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 20479≤30000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 3 = (256000/255999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^12*5^3-1)=true := by decide +kernel
    have parity : Odd (12+3:ℕ) := by decide
    have he : ((2:ℕ)^12*5^3-1)=511999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 7 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 j =
      (107374182400000000000/107353986467425935237:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 0 = (655360/655237:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 8191≤30000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 2 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^13*5^2-1)=true := by decide +kernel
    have parity : Odd (13+2:ℕ) := by decide
    have he : ((2:ℕ)^13*5^2-1)=204799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 13 8 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have he : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root14 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 j =
      (1073741824000000000/1073714519107624959:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 1 = (40960/40959:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 3 = (1024000/1023999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 7 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 j =
      (26843545600000000000000/26843477438372106649599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 0 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^15*5^0-1)=true := by decide +kernel
    have parity : Odd (15+0:ℕ) := by decide
    have he : ((2:ℕ)^15*5^0-1)=32767 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 2 = (409600/409599:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^15*5^2-1)=true := by decide +kernel
    have parity : Odd (15+2:ℕ) := by decide
    have he : ((2:ℕ)^15*5^2-1)=819199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have he : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root16 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 1 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^16*5^1-1)=true := by decide +kernel
    have parity : Odd (16+1:ℕ) := by decide
    have he : ((2:ℕ)^16*5^1-1)=327679 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 j =
      (562949953421312000000000000000/562941019322842226691042495693:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 0 = (65536/65535:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 4 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have he : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root18 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 j =
      (2748779069440000000000000/2748774868156688794255359:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 1 = (655360/655359:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1310719≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1310719 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 3 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have he : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 j =
      (42949672960000/42949508857857:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 0 = (262144/262143:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬524287≤30000 := by decide
    have permitted : permittedParent 1 ∅ 524287 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 2 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have he : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬13107199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 6 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 19 8 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have he : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root20 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 1 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have he : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5242879≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 3 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 5 = (1:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddDeepLarge313Keep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private def rootCaps : List ℚ := [126953125/126835632, 353331200000/321434162763, 31232000000000000000000/24905400660546255679257, 128000000000000000000/125111210732828167263, 4096000000000/3895293126753, 250000000000/249997400001, 7536640000/7473133167, 102400000000000000/102257067464292231, 16000000000000/15998699840013, 6246400000000/6245159843871, 163840000000000000000/163833589350816025599, 335544320000000000/335524934524620789, 107374182400000000000/107353986467425935237, 1073741824000000000/1073714519107624959, 26843545600000000000000/26843477438372106649599, 1073741824000000000000000/1073741550950812266495999, 562949953421312000000000000000/562941019322842226691042495693, 2748779069440000000000000/2748774868156688794255359, 42949672960000/42949508857857, 40960000000/40959999999]

private theorem rootRow (i : Fin 20) :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows (i.val+1) j =
      rootCaps[i.val]! := by
  fin_cases i
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20

private theorem rootProduct :
    directedRootRectangle (oddDeepLarge313Keep) oddDeepLarge313Rows =
      ∏ i∈Finset.Icc (1:ℕ) 20, rootCaps[i-1]! := by
  unfold directedRootRectangle
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 9, directedRootFilteredFactor (oddDeepLarge313Keep) oddDeepLarge313Rows (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_deep_large313_a_le_nineteen {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (e_min : 512≤e)
    (core : oddFourCore⊆P)
    (supplier313 : ∃ p∈P, 313∣p+1 ∧ 15649≤p)
    (supplier499 : ∃ p∈P, 499∣p+1 ∧ 102793≤p) : a≤19 := by
  by_contra! tooLarge
  have slotCap : ∀ s∈oddFourSlots, abundance s.2*profileWeight oddDeepLarge313Rows s.2≤profileWeight oddDeepLarge313Rows s.1 :=
    by decide +kernel
  have gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^512)*((abundance 3*profileWeight oddDeepLarge313Rows 3)*
      directedRootRectangle oddDeepLarge313Keep oddDeepLarge313Rows/(1-directedRootTailLoss)) < 2 := by
    rw [rootProduct]
    decide +kernel
  exact five_odd_deep_large313_excludes rowsChecked slotCap gap prime balance odd no2mod3
    (by omega) e_min core supplier313 supplier499

end Erdos1052.ForcedCore
