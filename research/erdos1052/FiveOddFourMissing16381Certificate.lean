import research.erdos1052.FiveOddFourAfter19477Profile

/-! A rational profile excluding absence of 16381 after 19477 in the 5839 branch. -/

namespace Erdos1052.ForcedCore

private abbrev oddFourMissing16381Gate := oddFourAfter19477Gate 16381
private abbrev oddFourMissing16381Edge := oddFourAfter19477Edge 16381
private abbrev oddFourMissing16381Keep := oddFourAfter19477Keep 16381 3600000

private def oddFourMissing16381Rows : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 430080/395029⟩,
  ⟨13, 0, 399360/395029⟩,
  ⟨19, 0, 486400/467079⟩,
  ⟨31, 0, 1081280/1061469⟩,
  ⟨37, 0, 473600/467079⟩,
  ⟨61, 0, 1063840/1061469⟩,
  ⟨73, 0, 467200/467079⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 0, 395520/395029⟩,
  ⟨127, 0, 1270000/1269249⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 0, 955200/952723⟩,
  ⟨313, 0, 1⟩,
  ⟨397, 31, 952800/952723⟩,
  ⟨487, 0, 1061660/1061469⟩,
  ⟨499, 0, 1996000/1993989⟩,
  ⟨823, 43, 395040/395029⟩,
  ⟨997, 181, 1994000/1993989⟩,
  ⟨1249, 0, 312250/312231⟩,
  ⟨1279, 0, 1637120/1636119⟩,
  ⟨1999, 0, 127936/127923⟩,
  ⟨2539, 0, 1269500/1269249⟩,
  ⟨2557, 0, 1636480/1636119⟩,
  ⟨4999, 360, 1804639/1804638⟩,
  ⟨5077, 249, 1269250/1269249⟩,
  ⟨5113, 7, 1636160/1636119⟩,
  ⟨5119, 255, 1310464/1310463⟩,
  ⟨5839, 0, 467120/467079⟩,
  ⟨8191, 18, 450505/450502⟩,
  ⟨9739, 0, 1061551/1061469⟩,
  ⟨11677, 0, 467080/467079⟩,
  ⟨12703, 37, 952725/952723⟩,
  ⟨12799, 37, 959925/959923⟩,
  ⟨15991, 0, 127928/127923⟩,
  ⟨19477, 0, 2122993/2122938⟩,
  ⟨20479, 11, 245748/245747⟩,
  ⟨24979, 1, 624475/624462⟩,
  ⟨31249, 1, 2499920/2499877⟩,
  ⟨31981, 0, 127924/127923⟩,
  ⟨38953, 0, 4245877/4245876⟩,
  ⟨40903, 39, 1636120/1636119⟩,
  ⟨41149, 6, 1975152/1975145⟩,
  ⟨49957, 24, 1248925/1248924⟩,
  ⟨49999, 9, 499990/499989⟩,
  ⟨51199, 1, 460791/460784⟩,
  ⟨62497, 13, 2499880/2499877⟩,
  ⟨65839, 9, 658390/658389⟩,
  ⟨79999, 22, 1839977/1839976⟩,
  ⟨81919, 5, 491514/491513⟩,
  ⟨102397, 1, 921573/921568⟩,
  ⟨131071, 13, 1834994/1834993⟩,
  ⟨163819, 10, 1802009/1802008⟩,
  ⟨199399, 9, 1993990/1993989⟩,
  ⟨199999, 9, 1999990/1999989⟩,
  ⟨204793, 8, 1843137/1843136⟩,
  ⟨262111, 1, 2096888/2096883⟩,
  ⟨329191, 5, 1975146/1975145⟩,
  ⟨409579, 1, 1228737/1228735⟩,
  ⟨524221, 3, 2096884/2096883⟩,
  ⟨524287, 1, 2097148/2097145⟩,
  ⟨635149, 2, 1905447/1905446⟩,
  ⟨639949, 2, 1919847/1919846⟩,
  ⟨655351, 2, 1966053/1966052⟩,
  ⟨799999, 2, 2399997/2399996⟩,
  ⟨819157, 2, 2457471/2457470⟩,
  ⟨1048573, 1, 2097146/2097145⟩,
  ⟨1249939, 1, 2499878/2499877⟩,
  ⟨1249999, 0, 1249999/1249998⟩,
  ⟨1310719, 1, 2621438/2621437⟩,
  ⟨3124999, 0, 3124999/3124998⟩,
  ⟨3276799, 0, 3276799/3276798⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 430080/395029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 399360/395029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 486400/467079⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 1081280/1061469⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 473600/467079⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 0, 1063840/1061469⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    let r : ParentWeight := ⟨73, 0, 467200/467079⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    let r : ParentWeight := ⟨79, 0, 316/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 0, 395520/395029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 0, 1270000/1269249⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row11 :
    let r : ParentWeight := ⟨157, 0, 314/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 0, 955200/952723⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 31, 952800/952723⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row15 :
    let r : ParentWeight := ⟨487, 0, 1061660/1061469⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row16 :
    let r : ParentWeight := ⟨499, 0, 1996000/1993989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨823, 43, 395040/395029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row18 :
    let r : ParentWeight := ⟨997, 181, 1994000/1993989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row19 :
    let r : ParentWeight := ⟨1249, 0, 312250/312231⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1279, 0, 1637120/1636119⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1999, 0, 127936/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨2539, 0, 1269500/1269249⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2557, 0, 1636480/1636119⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨4999, 360, 1804639/1804638⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=347) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=421) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=743) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_smaller (d:=211) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=661) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=223) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=281) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨5077, 249, 1269250/1269249⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_smaller (d:=181) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_smaller (d:=223) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row26 :
    let r : ParentWeight := ⟨5113, 7, 1636160/1636119⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row27 :
    let r : ParentWeight := ⟨5119, 255, 1310464/1310463⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_smaller (d:=109) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=389) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_smaller (d:=211) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row28 :
    let r : ParentWeight := ⟨5839, 0, 467120/467079⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row29 :
    let r : ParentWeight := ⟨8191, 18, 450505/450502⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨9739, 0, 1061551/1061469⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨11677, 0, 467080/467079⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row32 :
    let r : ParentWeight := ⟨12703, 37, 952725/952723⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row33 :
    let r : ParentWeight := ⟨12799, 37, 959925/959923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row34 :
    let r : ParentWeight := ⟨15991, 0, 127928/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row35 :
    let r : ParentWeight := ⟨19477, 0, 2122993/2122938⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨20479, 11, 245748/245747⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨24979, 1, 624475/624462⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨31249, 1, 2499920/2499877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row39 :
    let r : ParentWeight := ⟨31981, 0, 127924/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨38953, 0, 4245877/4245876⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨40903, 39, 1636120/1636119⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row42 :
    let r : ParentWeight := ⟨41149, 6, 1975152/1975145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨49957, 24, 1248925/1248924⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=277) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨49999, 9, 499990/499989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row45 :
    let r : ParentWeight := ⟨51199, 1, 460791/460784⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨62497, 13, 2499880/2499877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row47 :
    let r : ParentWeight := ⟨65839, 9, 658390/658389⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row48 :
    let r : ParentWeight := ⟨79999, 22, 1839977/1839976⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=919) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=631) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row49 :
    let r : ParentWeight := ⟨81919, 5, 491514/491513⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row50 :
    let r : ParentWeight := ⟨102397, 1, 921573/921568⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row51 :
    let r : ParentWeight := ⟨131071, 13, 1834994/1834993⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_composite (d:=311) (by decide) (by decide) (by decide))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row52 :
    let r : ParentWeight := ⟨163819, 10, 1802009/1802008⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row53 :
    let r : ParentWeight := ⟨199399, 9, 1993990/1993989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row54 :
    let r : ParentWeight := ⟨199999, 9, 1999990/1999989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row55 :
    let r : ParentWeight := ⟨204793, 8, 1843137/1843136⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row56 :
    let r : ParentWeight := ⟨262111, 1, 2096888/2096883⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row57 :
    let r : ParentWeight := ⟨329191, 5, 1975146/1975145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row58 :
    let r : ParentWeight := ⟨409579, 1, 1228737/1228735⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row59 :
    let r : ParentWeight := ⟨524221, 3, 2096884/2096883⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row60 :
    let r : ParentWeight := ⟨524287, 1, 2097148/2097145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row61 :
    let r : ParentWeight := ⟨635149, 2, 1905447/1905446⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row62 :
    let r : ParentWeight := ⟨639949, 2, 1919847/1919846⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row63 :
    let r : ParentWeight := ⟨655351, 2, 1966053/1966052⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row64 :
    let r : ParentWeight := ⟨799999, 2, 2399997/2399996⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row65 :
    let r : ParentWeight := ⟨819157, 2, 2457471/2457470⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row66 :
    let r : ParentWeight := ⟨1048573, 1, 2097146/2097145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row67 :
    let r : ParentWeight := ⟨1249939, 1, 2499878/2499877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row68 :
    let r : ParentWeight := ⟨1249999, 0, 1249999/1249998⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  exact Fin.elim0 i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row69 :
    let r : ParentWeight := ⟨1310719, 1, 2621438/2621437⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (after19477_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row70 :
    let r : ParentWeight := ⟨3124999, 0, 3124999/3124998⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  exact Fin.elim0 i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row71 :
    let r : ParentWeight := ⟨3276799, 0, 3276799/3276798⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourAfter19477Special → windowValue (oddFourMissing16381Edge r.prime) r.width (profileWeight oddFourMissing16381Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  exact Fin.elim0 i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rowsChecked :
    directedProfileOK oddFourAfter19477Special oddFourMissing16381Edge oddFourMissing16381Rows=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFourMissing16381Rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact decide_eq_true row62
  · exact decide_eq_true row63
  · exact decide_eq_true row64
  · exact decide_eq_true row65
  · exact decide_eq_true row66
  · exact decide_eq_true row67
  · exact decide_eq_true row68
  · exact decide_eq_true row69
  · exact decide_eq_true row70
  · exact decide_eq_true row71

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 j =
      (781250000000/780539095587:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 0 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 4 = (312500/312231:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249≤3600000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 6 = (2500000/2499877:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31249≤3600000 := by decide
    have prime : Nat.Prime 31249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 1 8 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^1*5^8-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root2 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 j =
      (1024000000000/931350388131:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 1 = (512000/467079:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 19≤3600000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 3 = (2000000/1993989:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 499≤3600000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 5 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 7 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^2*5^7-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 j =
      (3891200000000000000000/3102982806427904257737:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 0 = (491520/395029:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 7≤3600000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 2 = (960000/952723:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199≤3600000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 4 = (902500/902319:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 4999≤3600000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^3*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have he : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3124999≤3600000 := by decide
    have prime : Nat.Prime 3124999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root4 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 j =
      (12800000000000000000/12512173143685313889:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 1 = (320/313:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79≤3600000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 3 = (128000/127923:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1999≤3600000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 5 = (500000/499989:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 49999≤3600000 := by decide
    have prime : Nat.Prime 49999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 7 = (625000/624999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249999≤3600000 := by decide
    have prime : Nat.Prime 1249999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 j =
      (6976000000000/6634180188531:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 0 = (1116160/1061469:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31≤3600000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 4 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^5*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have he : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12499999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 12499999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root6 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 j =
      (5000000000000/4999970500011:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 1 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 5 = (2000000/1999989:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199999≤3600000 := by decide
    have prime : Nat.Prime 199999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬4999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 j =
      (294400000000/291923462253:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 0 = (1280000/1269249:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 127≤3600000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 4 = (230000/229997:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79999≤3600000 := by decide
    have prime : Nat.Prime 79999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^7*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 7 8 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have he : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬49999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root8 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 j =
      (3276800000000000000/3272232219046745373:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 1 = (1638400/1636119:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1279≤3600000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^8*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 5 = (600000/599999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 799999≤3600000 := by decide
    have prime : Nat.Prime 799999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬19999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 j =
      (32000000000000/31997433013359:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 0 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 2 = (960000/959923:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12799≤3600000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 4 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^9*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have he : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have he : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬199999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root10 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 j =
      (52428800000000/52418518689537:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 1 = (1310720/1310463:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 5119≤3600000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^10*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 5 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^10*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬79999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 j =
      (20480000000000000000/20479287557735114311:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 0 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 2 = (28800/28799:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 51199≤3600000 := by decide
    have prime : Nat.Prime 51199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 4 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^11*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have he : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬799999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root12 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 j =
      (524288000000/524260184751:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 1 = (245760/245747:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 20479≤3600000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^12*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 7 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬319999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 j =
      (36909875200000000000/36905108847293665251:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 0 = (225280/225251:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 8191≤3600000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^13*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 13 8 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have he : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3199999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root14 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 j =
      (4194304000000/4194244102829:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 1 = (491520/491513:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 81919≤3600000 := by decide
    have prime : Nat.Prime 81919 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 2047999≤3600000 := by decide
    have composite : ¬Nat.Prime 2047999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 7 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1279999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 j =
      (65536000000000000/65535993589760001:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 0 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^15*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^15*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have he : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root16 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 1 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^16*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 j =
      (11258999068426240000000000000000/11258900150086433923884468956601:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 0 = (1835008/1834993:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 131071≤3600000 := by decide
    have prime : Nat.Prime 131071 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3276799≤3600000 := by decide
    have prime : Nat.Prime 3276799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 4 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have he : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root18 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 j =
      (10995116277760000000000000/10995103666930744527421437:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 1 = (2621440/2621437:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1310719≤3600000 := by decide
    have prime : Nat.Prime 1310719 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have he : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 j =
      (68719476736000/68719246940571:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 0 = (2097152/2097145:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 524287≤3600000 := by decide
    have prime : Nat.Prime 524287 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 2 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have he : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬13107199≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 6 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 19 8 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have he : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root20 :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 1 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have he : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5242879≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 3 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 5 = (1:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFourMissing16381Keep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999999≤3600000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private def rootCaps : List ℚ := [781250000000/780539095587, 1024000000000/931350388131, 3891200000000000000000/3102982806427904257737, 12800000000000000000/12512173143685313889, 6976000000000/6634180188531, 5000000000000/4999970500011, 294400000000/291923462253, 3276800000000000000/3272232219046745373, 32000000000000/31997433013359, 52428800000000/52418518689537, 20480000000000000000/20479287557735114311, 524288000000/524260184751, 36909875200000000000/36905108847293665251, 4194304000000/4194244102829, 65536000000000000/65535993589760001, 1073741824000000000000000/1073741550950812266495999, 11258999068426240000000000000000/11258900150086433923884468956601, 10995116277760000000000000/10995103666930744527421437, 68719476736000/68719246940571, 40960000000/40959999999]

private theorem rootRow (i : Fin 20) :
    ∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows (i.val+1) j =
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
    directedRootRectangleAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows =
      ∏ i∈Finset.Icc (1:ℕ) 20, rootCaps[i-1]! := by
  unfold directedRootRectangleAt
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 9, directedRootFilteredFactorAt 3600000 (oddFourMissing16381Keep) oddFourMissing16381Rows (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_997_forces_16381_after_19477 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (ares : a%6=1) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (e3 : ¬3∣e) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p5839 : 5839∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) : 16381∈P := by
  by_contra absent
  have slotCap : ∀ s∈oddFourAfter19477Slots,
      abundance s.2*profileWeight oddFourMissing16381Rows s.2≤profileWeight oddFourMissing16381Rows s.1 := by decide +kernel
  have cap11677 : (934160/934158:ℚ)≤profileWeight oddFourMissing16381Rows 11677 := by decide +kernel
  have cap15991 : (319820/319818:ℚ)≤profileWeight oddFourMissing16381Rows 15991 := by decide +kernel
  have cap31981 : (255848/255846:ℚ)≤profileWeight oddFourMissing16381Rows 31981 := by decide +kernel
  have link31981 : abundance 31981*profileWeight oddFourMissing16381Rows 31981≤profileWeight oddFourMissing16381Rows 15991 :=
    by decide +kernel
  have cap19477 : (389540/389538:ℚ)≤profileWeight oddFourMissing16381Rows 19477 := by decide +kernel
  have cap38953 : (8491754/8491752:ℚ)≤profileWeight oddFourMissing16381Rows 38953 := by decide +kernel
  have link38953 : abundance 38953*profileWeight oddFourMissing16381Rows 38953≤profileWeight oddFourMissing16381Rows 19477 :=
    by decide +kernel
  have gap : (1+1/(2:ℚ)^103)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFourMissing16381Rows 3)*
      directedRootRectangleAt 3600000 oddFourMissing16381Keep oddFourMissing16381Rows/(1-directedRootTailLoss)) < 2 := by
    rw [rootProduct]
    decide +kernel
  have missingPrime : Nat.Prime 16381 := by
    have limit : Nat.sqrt 16381 < 128 := Nat.sqrt_lt.mpr (by decide)
    have test : ∀ m : Fin 128, 2 ≤ m.val → ¬ m.val ∣ 16381 := by decide +kernel
    exact Nat.prime_def_le_sqrt.mpr ⟨by decide,fun m hm hi => test ⟨m,hi.trans_lt limit⟩ hm⟩
  exact five_odd_four_after_19477_excludes (by decide) rowsChecked slotCap cap11677 cap15991 cap31981
    link31981 cap19477 cap38953 link38953 gap prime balance ares no2mod3 minimum emin four e3 core no313
    p997 p5839 source127 source997 missingPrime (by decide) (by decide) absent

end Erdos1052.ForcedCore
