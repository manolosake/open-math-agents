import research.erdos1052.FiveOddFour997Profile

/-! A rational profile excluding absence of 823 when 997 has a large supplier. -/

namespace Erdos1052.ForcedCore

private def oddFour997Rows823 : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 197120/181261⟩,
  ⟨13, 0, 183040/181261⟩,
  ⟨19, 0, 22800/21877⟩,
  ⟨31, 0, 158720/155811⟩,
  ⟨37, 0, 22200/21877⟩,
  ⟨61, 7, 156160/155811⟩,
  ⟨73, 13, 21900/21877⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 92, 181280/181261⟩,
  ⟨127, 13, 31750/31731⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 1, 127360/127029⟩,
  ⟨313, 0, 1⟩,
  ⟨397, 29, 127040/127029⟩,
  ⟨487, 11, 155840/155811⟩,
  ⟨499, 0, 33433/33399⟩,
  ⟨997, 66, 66799/66798⟩,
  ⟨1249, 11, 14988/14987⟩,
  ⟨1279, 1, 163712/163611⟩,
  ⟨1459, 1, 21885/21877⟩,
  ⟨1999, 4, 127936/127923⟩,
  ⟨2539, 1, 63475/63462⟩,
  ⟨2557, 1, 163648/163611⟩,
  ⟨2917, 14, 43755/43754⟩,
  ⟨4999, 15, 79984/79983⟩,
  ⟨5077, 24, 126925/126924⟩,
  ⟨5113, 6, 163616/163611⟩,
  ⟨5119, 24, 127975/127974⟩,
  ⟨8191, 1, 131056/131047⟩,
  ⟨9739, 1, 155824/155811⟩,
  ⟨11329, 5, 181264/181261⟩,
  ⟨12703, 9, 127030/127029⟩,
  ⟨12799, 9, 127990/127989⟩,
  ⟨13183, 5, 210928/210925⟩,
  ⟨15991, 1, 127928/127923⟩,
  ⟨16381, 7, 131048/131047⟩,
  ⟨17467, 7, 139736/139735⟩,
  ⟨17509, 3, 70036/70035⟩,
  ⟨18127, 6, 126889/126888⟩,
  ⟨19477, 1, 155816/155811⟩,
  ⟨20479, 6, 143353/143352⟩,
  ⟨24979, 1, 74937/74935⟩,
  ⟨31981, 3, 127924/127923⟩,
  ⟨38953, 3, 155812/155811⟩,
  ⟨40903, 3, 163612/163611⟩,
  ⟨49957, 2, 149871/149870⟩,
  ⟨58339, 2, 175017/175016⟩,
  ⟨90631, 1, 181262/181261⟩,
  ⟨105463, 1, 210926/210925⟩,
  ⟨121633, 1, 243266/243265⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 197120/181261⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 183040/181261⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 22800/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 158720/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 22200/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 7, 156160/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨73, 13, 21900/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨79, 0, 316/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 92, 181280/181261⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 13, 31750/31731⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨157, 0, 314/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 1, 127360/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 29, 127040/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
  · exact Or.inr (by decide +kernel)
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
    let r : ParentWeight := ⟨487, 11, 155840/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨499, 0, 33433/33399⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨997, 66, 66799/66798⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row18 :
    let r : ParentWeight := ⟨1249, 11, 14988/14987⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row19 :
    let r : ParentWeight := ⟨1279, 1, 163712/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1459, 1, 21885/21877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1999, 4, 127936/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨2539, 1, 63475/63462⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2557, 1, 163648/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨2917, 14, 43755/43754⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨4999, 15, 79984/79983⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row26 :
    let r : ParentWeight := ⟨5077, 24, 126925/126924⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row27 :
    let r : ParentWeight := ⟨5113, 6, 163616/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row28 :
    let r : ParentWeight := ⟨5119, 24, 127975/127974⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row29 :
    let r : ParentWeight := ⟨8191, 1, 131056/131047⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨9739, 1, 155824/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨11329, 5, 181264/181261⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row32 :
    let r : ParentWeight := ⟨12703, 9, 127030/127029⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row33 :
    let r : ParentWeight := ⟨12799, 9, 127990/127989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row34 :
    let r : ParentWeight := ⟨13183, 5, 210928/210925⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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
private theorem row35 :
    let r : ParentWeight := ⟨15991, 1, 127928/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨16381, 7, 131048/131047⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨17467, 7, 139736/139735⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨17509, 3, 70036/70035⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row39 :
    let r : ParentWeight := ⟨18127, 6, 126889/126888⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨19477, 1, 155816/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨20479, 6, 143353/143352⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row42 :
    let r : ParentWeight := ⟨24979, 1, 74937/74935⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨31981, 3, 127924/127923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨38953, 3, 155812/155811⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row45 :
    let r : ParentWeight := ⟨40903, 3, 163612/163611⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨49957, 2, 149871/149870⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row47 :
    let r : ParentWeight := ⟨58339, 2, 175017/175016⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row48 :
    let r : ParentWeight := ⟨90631, 1, 181262/181261⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row49 :
    let r : ParentWeight := ⟨105463, 1, 210926/210925⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row50 :
    let r : ParentWeight := ⟨121633, 1, 243266/243265⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFour997Special → windowValue (oddFour997Gate 823) r.width (profileWeight oddFour997Rows823) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rowsChecked :
    directedProfileOK oddFour997Special (fun _ => oddFour997Gate 823) oddFour997Rows823=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFour997Rows823,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 j =
      (9765625/9756537:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 0 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 2 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 4 = (15000/14987:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1249≤30000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 6 = (15625/15624:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31249≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31249 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 1 8 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^1*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 j =
      (268000000/243556641:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 1 = (24000/21877:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 19≤30000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 3 = (33500/33399:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 499≤30000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 5 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 7 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^2*5^7-1)=true := by decide +kernel
    have parity : Odd (2+7:ℕ) := by decide
    have he : ((2:ℕ)^2*5^7-1)=312499 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬312499≤30000 := by decide
    have permitted : permittedParent 1 ∅ 312499 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 j =
      (3604480000000000000000/2877561992201844778173:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 0 = (225280/181261:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 7≤30000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 2 = (128000/127029:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 199≤30000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 4 = (80000/79983:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 4999≤30000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^3*5^6-1)=true := by decide +kernel
    have parity : Odd (3+6:ℕ) := by decide
    have he : ((2:ℕ)^3*5^6-1)=124999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬124999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 124999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 3 8 = (1562500/1562499:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^3*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 j =
      (640000000000000000/625597395980689899:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 1 = (320/313:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 79≤30000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 3 = (128000/127923:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1999≤30000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 5 = (25000/24999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬49999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 49999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 7 = (625000/624999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1249999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1249999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 j =
      (1024000000000/973818594189:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 0 = (163840/155811:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 31≤30000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 2 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 4 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^5*5^6-1)=true := by decide +kernel
    have parity : Odd (5+6:ℕ) := by decide
    have he : ((2:ℕ)^5*5^6-1)=499999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬499999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^5*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 j =
      (250000000000/249997400001:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 1 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 3 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 5 = (100000/99999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 7 = (2500000/2499999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬4999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 4999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 j =
      (1280000000/1269208269:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 0 = (32000/31731:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 127≤30000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 2 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 4 = (40000/39999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^7*5^6-1)=true := by decide +kernel
    have parity : Odd (7+6:ℕ) := by decide
    have he : ((2:ℕ)^7*5^6-1)=1999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 7 8 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^7*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 j =
      (655360000000000000/654442298445763611:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 1 = (163840/163611:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 1279≤30000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 3 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^8*5^3-1)=true := by decide +kernel
    have parity : Odd (8+3:ℕ) := by decide
    have he : ((2:ℕ)^8*5^3-1)=31999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 5 = (400000/399999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬19999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 j =
      (12800000000000/12798899872011:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 0 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 2 = (128000/127989:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 12799≤30000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 4 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^9*5^4-1)=true := by decide +kernel
    have parity : Odd (9+4:ℕ) := by decide
    have he : ((2:ℕ)^9*5^4-1)=319999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^9*5^6-1)=true := by decide +kernel
    have parity : Odd (9+6:ℕ) := by decide
    have he : ((2:ℕ)^9*5^6-1)=7999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬7999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 7999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^9*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 j =
      (2560000000000/2559479936013:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 1 = (64000/63987:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 5119≤30000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 3 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^10*5^3-1)=true := by decide +kernel
    have parity : Odd (10+3:ℕ) := by decide
    have he : ((2:ℕ)^10*5^3-1)=127999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 5 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^10*5^5-1)=true := by decide +kernel
    have parity : Odd (10+5:ℕ) := by decide
    have he : ((2:ℕ)^10*5^5-1)=3199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3199999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬79999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 j =
      (163840000000000000000/163833589350816025599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 0 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactor,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 2 = (25600/25599:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 4 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^11*5^4-1)=true := by decide +kernel
    have parity : Odd (11+4:ℕ) := by decide
    have he : ((2:ℕ)^11*5^4-1)=1279999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬31999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^11*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 j =
      (29360128000000000/29358370331153919:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 1 = (17920/17919:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 20479≤30000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 3 = (256000/255999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^12*5^3-1)=true := by decide +kernel
    have parity : Odd (12+3:ℕ) := by decide
    have he : ((2:ℕ)^12*5^3-1)=511999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 5 = (6400000/6399999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬12799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 12799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 7 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬319999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 j =
      (21474836480000000000/21470731757511811047:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 0 = (131072/131047:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have small : 8191≤30000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 2 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^13*5^2-1)=true := by decide +kernel
    have parity : Odd (13+2:ℕ) := by decide
    have he : ((2:ℕ)^13*5^2-1)=204799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 4 = (2560000/2559999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬127999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 13 8 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^13*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 j =
      (1073741824000000000/1073714519107624959:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 1 = (40960/40959:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 3 = (1024000/1023999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬51199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 7 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1279999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 j =
      (26843545600000000000000/26843477438372106649599:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 0 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^15*5^0-1)=true := by decide +kernel
    have parity : Odd (15+0:ℕ) := by decide
    have he : ((2:ℕ)^15*5^0-1)=32767 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 2 = (409600/409599:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^15*5^2-1)=true := by decide +kernel
    have parity : Odd (15+2:ℕ) := by decide
    have he : ((2:ℕ)^15*5^2-1)=819199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬511999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^15*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 j =
      (1073741824000000000000000/1073741550950812266495999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 1 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^16*5^1-1)=true := by decide +kernel
    have parity : Odd (16+1:ℕ) := by decide
    have he : ((2:ℕ)^16*5^1-1)=327679 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 3 = (4096000/4095999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬204799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5119999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 j =
      (562949953421312000000000000000/562941019322842226691042495693:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 0 = (65536/65535:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 2 = (1638400/1638399:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 4 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬2047999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^17*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 j =
      (2748779069440000000000000/2748774868156688794255359:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 1 = (655360/655359:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬1310719≤30000 := by decide
    have permitted : permittedParent 1 ∅ 1310719 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 3 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have he : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬32767999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬819199999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬20479999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 j =
      (42949672960000/42949508857857:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 0 = (262144/262143:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬524287≤30000 := by decide
    have permitted : permittedParent 1 ∅ 524287 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 2 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^19*5^2-1)=true := by decide +kernel
    have parity : Odd (19+2:ℕ) := by decide
    have he : ((2:ℕ)^19*5^2-1)=13107199 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬13107199≤30000 := by decide
    have permitted : permittedParent 1 ∅ 13107199 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬327679999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 6 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬8191999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 19 8 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^19*5^8-1)=true := by decide +kernel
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
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 j =
      (40960000000/40959999999:ℚ) := by
  have c0 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c1 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 1 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^20*5^1-1)=true := by decide +kernel
    have parity : Odd (20+1:ℕ) := by decide
    have he : ((2:ℕ)^20*5^1-1)=5242879 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬5242879≤30000 := by decide
    have permitted : permittedParent 1 ∅ 5242879 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c3 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 3 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬131071999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c5 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 5 = (1:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬3276799999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  have c7 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFour997Keep 823 ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactor
    rw [if_pos keep]
    unfold directedRootFactor
    have large : ¬81919999999≤30000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactor,directedRootFactor,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8]
  all_goals norm_num

private def rootCaps : List ℚ := [9765625/9756537, 268000000/243556641, 3604480000000000000000/2877561992201844778173, 640000000000000000/625597395980689899, 1024000000000/973818594189, 250000000000/249997400001, 1280000000/1269208269, 655360000000000000/654442298445763611, 12800000000000/12798899872011, 2560000000000/2559479936013, 163840000000000000000/163833589350816025599, 29360128000000000/29358370331153919, 21474836480000000000/21470731757511811047, 1073741824000000000/1073714519107624959, 26843545600000000000000/26843477438372106649599, 1073741824000000000000000/1073741550950812266495999, 562949953421312000000000000000/562941019322842226691042495693, 2748779069440000000000000/2748774868156688794255359, 42949672960000/42949508857857, 40960000000/40959999999]

private theorem rootRow (i : Fin 20) :
    ∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 (i.val+1) j =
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
    directedRootRectangle (oddFour997Keep 823) oddFour997Rows823 =
      ∏ i∈Finset.Icc (1:ℕ) 20, rootCaps[i-1]! := by
  unfold directedRootRectangle
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 9, directedRootFilteredFactor (oddFour997Keep 823) oddFour997Rows823 (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_997_forces_823 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1)) = 2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (core : oddFourCore⊆P) (no313 : ∀ p∈P, ¬313∣p+1) (p997 : 997∈P)
    (supplier : ∃ p∈P, 997∣p+1 ∧ 121633≤p) : 823∈P := by
  by_contra absent
  have slotCap : ∀ s∈oddFour997Slots, abundance s.2*profileWeight oddFour997Rows823 s.2≤profileWeight oddFour997Rows823 s.1 :=
    by decide +kernel
  have gap : (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFour997Rows823 3)*
      directedRootRectangle (oddFour997Keep 823) oddFour997Rows823/(1-directedRootTailLoss)) < 2 := by
    rw [rootProduct]
    decide +kernel
  exact five_odd_four_997_excludes rowsChecked slotCap gap prime balance odd no2mod3
    minimum emin core absent (by decide +kernel) (by decide) (by decide) no313 p997 supplier

end Erdos1052.ForcedCore
