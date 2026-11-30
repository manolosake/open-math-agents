import research.erdos1052.FiveOddFourDeepChainAt29179Profile

/-! One rational profile forces 49999, 79999 and 81919 in the 29179 branch. -/

namespace Erdos1052.ForcedCore.MandatoryRootsAt29179

private abbrev oddFourDeepChainMandatoryRootsAt29179Gate := oddFourHigh1459Gate 11
private abbrev oddFourDeepChainMandatoryRootsAt29179Edge := oddFourHigh1459Edge 11
abbrev oddFourDeepChainMandatoryRootsAt29179Keep := oddFourHigh1459KeepAt 11 57600000

def oddFourDeepChainMandatoryRootsAt29179Rows : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 35840000/32919097⟩,
  ⟨13, 0, 33280000/32919097⟩,
  ⟨19, 0, 7782400/7469823⟩,
  ⟨31, 0, 5079040/4986099⟩,
  ⟨37, 0, 7577600/7469823⟩,
  ⟨61, 0, 4997120/4986099⟩,
  ⟨73, 0, 7475200/7469823⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 0, 32960000/32919097⟩,
  ⟨127, 0, 20320000/20311839⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 0, 6113280/6097429⟩,
  ⟨313, 0, 1⟩,
  ⟨397, 31, 6097920/6097429⟩,
  ⟨487, 0, 4986880/4986099⟩,
  ⟨499, 0, 14471000/14456427⟩,
  ⟨823, 44, 32920000/32919097⟩,
  ⟨997, 198, 14456500/14456427⟩,
  ⟨1249, 0, 38094500/38092197⟩,
  ⟨1279, 0, 20464000/20455839⟩,
  ⟨1459, 0, 7470080/7469823⟩,
  ⟨1999, 0, 23156416/23154153⟩,
  ⟨2539, 0, 20312000/20311839⟩,
  ⟨2557, 0, 20456000/20455839⟩,
  ⟨4999, 0, 3004399/3004398⟩,
  ⟨5119, 0, 2047600/2047599⟩,
  ⟨8191, 0, 1630009/1629999⟩,
  ⟨9739, 0, 4986368/4986099⟩,
  ⟨12703, 43, 6097440/6097429⟩,
  ⟨12799, 46, 4799625/4799617⟩,
  ⟨15991, 0, 23154968/23154153⟩,
  ⟨19477, 0, 4986112/4986099⟩,
  ⟨20479, 13, 32766400/32766277⟩,
  ⟨24979, 0, 38092975/38092197⟩,
  ⟨29179, 0, 7469824/7469823⟩,
  ⟨31249, 0, 31998976/31998435⟩,
  ⟨31981, 0, 23154244/23154153⟩,
  ⟨41149, 7, 32919200/32919097⟩,
  ⟨46687, 0, 1⟩,
  ⟨49957, 0, 76184425/76184394⟩,
  ⟨49999, 13, 14999700/14999677⟩,
  ⟨51199, 1, 32767360/32766877⟩,
  ⟨62497, 0, 31998464/31998435⟩,
  ⟨65839, 12, 14484580/14484563⟩,
  ⟨79999, 44, 31999600/31999591⟩,
  ⟨81919, 6, 15728448/15728419⟩,
  ⟨102397, 1, 32767040/32766877⟩,
  ⟨126949, 0, 20311840/20311839⟩,
  ⟨127849, 0, 20455840/20455839⟩,
  ⟨131071, 25, 16777088/16777083⟩,
  ⟨163819, 0, 32599981/32599980⟩,
  ⟨199399, 144, 28912855/28912854⟩,
  ⟨199999, 144, 28999855/28999854⟩,
  ⟨204793, 53, 32766880/32766877⟩,
  ⟨255847, 0, 46308307/46308306⟩,
  ⟨262111, 0, 8387552/8387535⟩,
  ⟨329191, 33, 32919100/32919097⟩,
  ⟨389539, 0, 24930496/24930495⟩,
  ⟨409579, 1, 32766320/32766277⟩,
  ⟨524221, 0, 8387536/8387535⟩,
  ⟨524287, 1, 29360072/29360043⟩,
  ⟨623263, 0, 2493052/2493051⟩,
  ⟨635149, 6, 30487152/30487145⟩,
  ⟨639949, 14, 9599235/9599234⟩,
  ⟨655351, 4, 15728424/15728419⟩,
  ⟨799999, 36, 29599963/29599962⟩,
  ⟨819157, 13, 32766280/32766277⟩,
  ⟨999979, 1, 14999685/14999677⟩,
  ⟨1048573, 27, 29360044/29360043⟩,
  ⟨1249939, 0, 159992192/159992175⟩,
  ⟨1249999, 1, 29999976/29999963⟩,
  ⟨1310719, 5, 7864314/7864313⟩,
  ⟨1316779, 1, 14484569/14484563⟩,
  ⟨1999957, 14, 29999355/29999354⟩,
  ⟨2497849, 0, 152368789/152368788⟩,
  ⟨2499997, 11, 29999964/29999963⟩,
  ⟨2620927, 0, 10483708/10483707⟩,
  ⟨2633557, 10, 28969127/28969126⟩,
  ⟨3124999, 9, 31249990/31249989⟩,
  ⟨3276799, 8, 29491191/29491190⟩,
  ⟨3999949, 7, 31999592/31999591⟩,
  ⟨4194271, 3, 16777084/16777083⟩,
  ⟨4999999, 5, 29999994/29999993⟩,
  ⟨5081191, 5, 30487146/30487145⟩,
  ⟨5242807, 1, 15728421/15728419⟩,
  ⟨5408917, 0, 54089170/54089169⟩,
  ⟨7812499, 3, 31249996/31249995⟩,
  ⟨9999511, 0, 159992176/159992175⟩,
  ⟨10485613, 2, 31456839/31456838⟩,
  ⟨10485751, 2, 31457253/31457252⟩,
  ⟨12499999, 2, 37499997/37499996⟩,
  ⟨12798979, 2, 38396937/38396936⟩,
  ⟨16383139, 1, 32766278/32766277⟩,
  ⟨16383439, 1, 32766878/32766877⟩,
  ⟨16459549, 1, 32919098/32919097⟩,
  ⟨19999999, 1, 39999998/39999997⟩,
  ⟨20479999, 1, 40959998/40959997⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 35840000/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 33280000/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 7782400/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 5079040/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 7577600/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 0, 4997120/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    let r : ParentWeight := ⟨73, 0, 7475200/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    let r : ParentWeight := ⟨79, 0, 316/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 0, 32960000/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 0, 20320000/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row11 :
    let r : ParentWeight := ⟨157, 0, 314/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 0, 6113280/6097429⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 31, 6097920/6097429⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row15 :
    let r : ParentWeight := ⟨487, 0, 4986880/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row16 :
    let r : ParentWeight := ⟨499, 0, 14471000/14456427⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨823, 44, 32920000/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row18 :
    let r : ParentWeight := ⟨997, 198, 14456500/14456427⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row19 :
    let r : ParentWeight := ⟨1249, 0, 38094500/38092197⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1279, 0, 20464000/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1459, 0, 7470080/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨1999, 0, 23156416/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2539, 0, 20312000/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨2557, 0, 20456000/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨4999, 0, 3004399/3004398⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row26 :
    let r : ParentWeight := ⟨5119, 0, 2047600/2047599⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row27 :
    let r : ParentWeight := ⟨8191, 0, 1630009/1629999⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row28 :
    let r : ParentWeight := ⟨9739, 0, 4986368/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row29 :
    let r : ParentWeight := ⟨12703, 43, 6097440/6097429⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨12799, 46, 4799625/4799617⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨15991, 0, 23154968/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row32 :
    let r : ParentWeight := ⟨19477, 0, 4986112/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row33 :
    let r : ParentWeight := ⟨20479, 13, 32766400/32766277⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row34 :
    let r : ParentWeight := ⟨24979, 0, 38092975/38092197⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row35 :
    let r : ParentWeight := ⟨29179, 0, 7469824/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨31249, 0, 31998976/31998435⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨31981, 0, 23154244/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨41149, 7, 32919200/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row39 :
    let r : ParentWeight := ⟨46687, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨49957, 0, 76184425/76184394⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨49999, 13, 14999700/14999677⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row42 :
    let r : ParentWeight := ⟨51199, 1, 32767360/32766877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨62497, 0, 31998464/31998435⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨65839, 12, 14484580/14484563⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row45 :
    let r : ParentWeight := ⟨79999, 44, 31999600/31999591⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=919) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=631) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨81919, 6, 15728448/15728419⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row47 :
    let r : ParentWeight := ⟨102397, 1, 32767040/32766877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row48 :
    let r : ParentWeight := ⟨126949, 0, 20311840/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row49 :
    let r : ParentWeight := ⟨127849, 0, 20455840/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row50 :
    let r : ParentWeight := ⟨131071, 25, 16777088/16777083⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=311) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=823) (by decide) (by decide) (by decide))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row51 :
    let r : ParentWeight := ⟨163819, 0, 32599981/32599980⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row52 :
    let r : ParentWeight := ⟨199399, 144, 28912855/28912854⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_smaller (d:=109) (by decide) (by norm_num) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row53 :
    let r : ParentWeight := ⟨199999, 144, 28999855/28999854⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=1361) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row54 :
    let r : ParentWeight := ⟨204793, 53, 32766880/32766877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row55 :
    let r : ParentWeight := ⟨255847, 0, 46308307/46308306⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row56 :
    let r : ParentWeight := ⟨262111, 0, 8387552/8387535⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row57 :
    let r : ParentWeight := ⟨329191, 33, 32919100/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row58 :
    let r : ParentWeight := ⟨389539, 0, 24930496/24930495⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row59 :
    let r : ParentWeight := ⟨409579, 1, 32766320/32766277⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row60 :
    let r : ParentWeight := ⟨524221, 0, 8387536/8387535⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row61 :
    let r : ParentWeight := ⟨524287, 1, 29360072/29360043⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row62 :
    let r : ParentWeight := ⟨623263, 0, 2493052/2493051⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row63 :
    let r : ParentWeight := ⟨635149, 6, 30487152/30487145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row64 :
    let r : ParentWeight := ⟨639949, 14, 9599235/9599234⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=757) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row65 :
    let r : ParentWeight := ⟨655351, 4, 15728424/15728419⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row66 :
    let r : ParentWeight := ⟨799999, 36, 29599963/29599962⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=1511) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row67 :
    let r : ParentWeight := ⟨819157, 13, 32766280/32766277⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row68 :
    let r : ParentWeight := ⟨999979, 1, 14999685/14999677⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row69 :
    let r : ParentWeight := ⟨1048573, 27, 29360044/29360043⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row70 :
    let r : ParentWeight := ⟨1249939, 0, 159992192/159992175⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row71 :
    let r : ParentWeight := ⟨1249999, 1, 29999976/29999963⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row72 :
    let r : ParentWeight := ⟨1310719, 5, 7864314/7864313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inr (by decide +kernel)
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row73 :
    let r : ParentWeight := ⟨1316779, 1, 14484569/14484563⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row74 :
    let r : ParentWeight := ⟨1999957, 14, 29999355/29999354⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row75 :
    let r : ParentWeight := ⟨2497849, 0, 152368789/152368788⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row76 :
    let r : ParentWeight := ⟨2499997, 11, 29999964/29999963⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row77 :
    let r : ParentWeight := ⟨2620927, 0, 10483708/10483707⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row78 :
    let r : ParentWeight := ⟨2633557, 10, 28969127/28969126⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row79 :
    let r : ParentWeight := ⟨3124999, 9, 31249990/31249989⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row80 :
    let r : ParentWeight := ⟨3276799, 8, 29491191/29491190⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row81 :
    let r : ParentWeight := ⟨3999949, 7, 31999592/31999591⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=439) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row82 :
    let r : ParentWeight := ⟨4194271, 3, 16777084/16777083⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row83 :
    let r : ParentWeight := ⟨4999999, 5, 29999994/29999993⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row84 :
    let r : ParentWeight := ⟨5081191, 5, 30487146/30487145⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=1657) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=1051) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row85 :
    let r : ParentWeight := ⟨5242807, 1, 15728421/15728419⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row86 :
    let r : ParentWeight := ⟨5408917, 0, 54089170/54089169⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row87 :
    let r : ParentWeight := ⟨7812499, 3, 31249996/31249995⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row88 :
    let r : ParentWeight := ⟨9999511, 0, 159992176/159992175⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row89 :
    let r : ParentWeight := ⟨10485613, 2, 31456839/31456838⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row90 :
    let r : ParentWeight := ⟨10485751, 2, 31457253/31457252⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=211) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row91 :
    let r : ParentWeight := ⟨12499999, 2, 37499997/37499996⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row92 :
    let r : ParentWeight := ⟨12798979, 2, 38396937/38396936⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row93 :
    let r : ParentWeight := ⟨16383139, 1, 32766278/32766277⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row94 :
    let r : ParentWeight := ⟨16383439, 1, 32766878/32766877⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row95 :
    let r : ParentWeight := ⟨16459549, 1, 32919098/32919097⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=2843) (by decide) (by decide) (by decide))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row96 :
    let r : ParentWeight := ⟨19999999, 1, 39999998/39999997⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row97 :
    let r : ParentWeight := ⟨20479999, 1, 40959998/40959997⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMandatoryRootsAt29179Edge r.prime) r.width (profileWeight oddFourDeepChainMandatoryRootsAt29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rowsChecked :
    directedProfileOK oddFourDeepChainAt29179Special oddFourDeepChainMandatoryRootsAt29179Edge oddFourDeepChainMandatoryRootsAt29179Rows=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFourDeepChainMandatoryRootsAt29179Rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact decide_eq_true row72
  · exact decide_eq_true row73
  · exact decide_eq_true row74
  · exact decide_eq_true row75
  · exact decide_eq_true row76
  · exact decide_eq_true row77
  · exact decide_eq_true row78
  · exact decide_eq_true row79
  · exact decide_eq_true row80
  · exact decide_eq_true row81
  · exact decide_eq_true row82
  · exact decide_eq_true row83
  · exact decide_eq_true row84
  · exact decide_eq_true row85
  · exact decide_eq_true row86
  · exact decide_eq_true row87
  · exact decide_eq_true row88
  · exact decide_eq_true row89
  · exact decide_eq_true row90
  · exact decide_eq_true row91
  · exact decide_eq_true row92
  · exact decide_eq_true row93
  · exact decide_eq_true row94
  · exact decide_eq_true row95
  · exact decide_eq_true row96
  · exact decide_eq_true row97

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 j =
      (3723144531250000000000/3719759169675044967471:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 4 = (38125000/38092197:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249≤57600000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 6 = (6400000/6399687:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31249≤57600000 := by decide
    have prime : Nat.Prime 31249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^8-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 9 = (1:ℚ) := by
    have parity : ¬Odd (1+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^10-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 11 = (1:ℚ) := by
    have parity : ¬Odd (1+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 1 12 = (244140625/244140624:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^1*5^12-1)=true := by decide +kernel
    have parity : Odd (1+12:ℕ) := by decide
    have he : ((2:ℕ)^1*5^12-1)=488281249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬488281249≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 488281249 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root2 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 j =
      (72500000000000000000000000000/65909992992384433165081371171:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 1 = (8192000/7469823:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 19≤57600000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 3 = (14500000/14456427:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 499≤57600000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^7-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 9 = (6250000/6249999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^9-1)=true := by decide +kernel
    have parity : Odd (2+9:ℕ) := by decide
    have he : ((2:ℕ)^2*5^9-1)=7812499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 7812499≤57600000 := by decide
    have prime : Nat.Prime 7812499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 10 = (1:ℚ) := by
    have parity : ¬Odd (2+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 11 = (97656250/97656249:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^2*5^11-1)=true := by decide +kernel
    have parity : Odd (2+11:ℕ) := by decide
    have he : ((2:ℕ)^2*5^11-1)=195312499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬195312499≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 195312499 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 2 12 = (1:ℚ) := by
    have parity : ¬Odd (2+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 j =
      (153856000000000000000000000000000000/122690453515536116561664162808168119:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 0 = (40960000/32919097:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 7≤57600000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 2 = (6144000/6097429:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199≤57600000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 4 = (1502500/1502199:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 4999≤57600000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 8 = (31250000/31249989:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have he : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3124999≤57600000 := by decide
    have prime : Nat.Prime 3124999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 9 = (1:ℚ) := by
    have parity : ¬Odd (3+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 10 = (39062500/39062499:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^10-1)=true := by decide +kernel
    have parity : Odd (3+10:ℕ) := by decide
    have he : ((2:ℕ)^3*5^10-1)=78124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬78124999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 78124999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 11 = (1:ℚ) := by
    have parity : ¬Odd (3+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 3 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^3*5^12-1)=true := by decide +kernel
    have parity : Odd (3+12:ℕ) := by decide
    have he : ((2:ℕ)^3*5^12-1)=1953124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1953124999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1953124999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root4 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 j =
      (1112064000000000000000000/1087062734020499692807813:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 1 = (320/313:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79≤57600000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 3 = (23168000/23154153:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1999≤57600000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 5 = (15000000/14999677:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 49999≤57600000 := by decide
    have prime : Nat.Prime 49999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 7 = (30000000/29999963:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249999≤57600000 := by decide
    have prime : Nat.Prime 1249999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^9-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 10 = (1:ℚ) := by
    have parity : ¬Odd (4+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^4*5^11-1)=true := by decide +kernel
    have parity : Odd (4+11:ℕ) := by decide
    have he : ((2:ℕ)^4*5^11-1)=781249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬781249999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 781249999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 4 12 = (1:ℚ) := by
    have parity : ¬Odd (4+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 j =
      (16384000000000/15581557712967:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 0 = (5242880/4986099:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31≤57600000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 8 = (9375000/9374999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have he : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12499999≤57600000 := by decide
    have prime : Nat.Prime 12499999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 9 = (1:ℚ) := by
    have parity : ¬Odd (5+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^10-1)=true := by decide +kernel
    have parity : Odd (5+10:ℕ) := by decide
    have he : ((2:ℕ)^5*5^10-1)=312499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬312499999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 312499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 11 = (1:ℚ) := by
    have parity : ¬Odd (5+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 5 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^5*5^12-1)=true := by decide +kernel
    have parity : Odd (5+12:ℕ) := by decide
    have he : ((2:ℕ)^5*5^12-1)=7812499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7812499999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 7812499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root6 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 j =
      (9062500000000000000000/9062452115428076333163:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 5 = (14500000/14499927:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199999≤57600000 := by decide
    have prime : Nat.Prime 199999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 7 = (30000000/29999993:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 4999999≤57600000 := by decide
    have prime : Nat.Prime 4999999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 9 = (62500000/62499999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^9-1)=true := by decide +kernel
    have parity : Odd (6+9:ℕ) := by decide
    have he : ((2:ℕ)^6*5^9-1)=124999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬124999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 124999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 10 = (1:ℚ) := by
    have parity : ¬Odd (6+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^6*5^11-1)=true := by decide +kernel
    have parity : Odd (6+11:ℕ) := by decide
    have he : ((2:ℕ)^6*5^11-1)=3124999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3124999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3124999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 6 12 = (1:ℚ) := by
    have parity : ¬Odd (6+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 j =
      (6400000000000000000000000000000000/6347368548596660358834924290457849:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 0 = (20480000/20311839:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 127≤57600000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 4 = (32000000/31999591:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79999≤57600000 := by decide
    have prime : Nat.Prime 79999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^8-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 9 = (1:ℚ) := by
    have parity : ¬Odd (7+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 10 = (625000000/624999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^10-1)=true := by decide +kernel
    have parity : Odd (7+10:ℕ) := by decide
    have he : ((2:ℕ)^7*5^10-1)=1249999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1249999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1249999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 11 = (1:ℚ) := by
    have parity : ¬Odd (7+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 7 12 = (15625000000/15624999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^7*5^12-1)=true := by decide +kernel
    have parity : Odd (7+12:ℕ) := by decide
    have he : ((2:ℕ)^7*5^12-1)=31249999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31249999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 31249999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root8 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 j =
      (512000000000000000000000000000000000000/511395277996086951855756601215534442779:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 1 = (20480000/20455839:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1279≤57600000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 5 = (14800000/14799981:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 799999≤57600000 := by decide
    have prime : Nat.Prime 799999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 7 = (40000000/39999997:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 19999999≤57600000 := by decide
    have prime : Nat.Prime 19999999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 9 = (250000000/249999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^9-1)=true := by decide +kernel
    have parity : Odd (8+9:ℕ) := by decide
    have he : ((2:ℕ)^8*5^9-1)=499999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬499999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 499999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 10 = (1:ℚ) := by
    have parity : ¬Odd (8+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 11 = (6250000000/6249999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^8*5^11-1)=true := by decide +kernel
    have parity : Odd (8+11:ℕ) := by decide
    have he : ((2:ℕ)^8*5^11-1)=12499999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12499999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 12499999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 8 12 = (1:ℚ) := by
    have parity : ¬Odd (8+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 j =
      (160000000000000/159987231733461:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 2 = (4800000/4799617:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12799≤57600000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have he : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬199999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 9 = (1:ℚ) := by
    have parity : ¬Odd (9+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^10-1)=true := by decide +kernel
    have parity : Odd (9+10:ℕ) := by decide
    have he : ((2:ℕ)^9*5^10-1)=4999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬4999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 4999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 11 = (1:ℚ) := by
    have parity : ¬Odd (9+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 9 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^9*5^12-1)=true := by decide +kernel
    have parity : Odd (9+12:ℕ) := by decide
    have he : ((2:ℕ)^9*5^12-1)=124999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬124999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 124999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root10 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 j =
      (81920000000000/81903957952401:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 1 = (2048000/2047599:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 5119≤57600000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬79999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^9-1)=true := by decide +kernel
    have parity : Odd (10+9:ℕ) := by decide
    have he : ((2:ℕ)^10*5^9-1)=1999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 10 = (1:ℚ) := by
    have parity : ¬Odd (10+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^10*5^11-1)=true := by decide +kernel
    have parity : Odd (10+11:ℕ) := by decide
    have he : ((2:ℕ)^10*5^11-1)=49999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬49999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 49999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 10 12 = (1:ℚ) := by
    have parity : ¬Odd (10+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 j =
      (3276800000000000000000000000/3276687691795173999232766877:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 2 = (32768000/32766877:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 51199≤57600000 := by decide
    have prime : Nat.Prime 51199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31999999≤57600000 := by decide
    have composite : ¬Nat.Prime 31999999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have he : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬799999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 9 = (1:ℚ) := by
    have parity : ¬Odd (11+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^10-1)=true := by decide +kernel
    have parity : Odd (11+10:ℕ) := by decide
    have he : ((2:ℕ)^11*5^10-1)=19999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬19999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 19999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 11 = (1:ℚ) := by
    have parity : ¬Odd (11+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 11 12 = (250000000000/249999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^11*5^12-1)=true := by decide +kernel
    have parity : Odd (11+12:ℕ) := by decide
    have he : ((2:ℕ)^11*5^12-1)=499999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬499999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 499999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root12 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 j =
      (13107200000000000000000000000/13106510796592307192032766277:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 1 = (32768000/32766277:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 20479≤57600000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12799999≤57600000 := by decide
    have composite : ¬Nat.Prime 12799999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬319999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 9 = (4000000000/3999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^9-1)=true := by decide +kernel
    have parity : Odd (12+9:ℕ) := by decide
    have he : ((2:ℕ)^12*5^9-1)=7999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 7999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 10 = (1:ℚ) := by
    have parity : ¬Odd (12+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 11 = (100000000000/99999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^12*5^11-1)=true := by decide +kernel
    have parity : Odd (12+11:ℕ) := by decide
    have he : ((2:ℕ)^12*5^11-1)=199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬199999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 12 12 = (1:ℚ) := by
    have parity : ¬Odd (12+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 j =
      (4173332480000000000000000000000000000/4172797374691547268255303279934370001:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 0 = (1630208/1629999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 8191≤57600000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 5119999≤57600000 := by decide
    have composite : ¬Nat.Prime 5119999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have he : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3199999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 9 = (1:ℚ) := by
    have parity : ¬Odd (13+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 10 = (40000000000/39999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^10-1)=true := by decide +kernel
    have parity : Odd (13+10:ℕ) := by decide
    have he : ((2:ℕ)^13*5^10-1)=79999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬79999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 79999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 11 = (1:ℚ) := by
    have parity : ¬Odd (13+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 13 12 = (1000000000000/999999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^13*5^12-1)=true := by decide +kernel
    have parity : Odd (13+12:ℕ) := by decide
    have he : ((2:ℕ)^13*5^12-1)=1999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root14 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 j =
      (2097152000000000000/2097122533328090527:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 1 = (15728640/15728419:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 81919≤57600000 := by decide
    have prime : Nat.Prime 81919 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 2047999≤57600000 := by decide
    have composite : ¬Nat.Prime 2047999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 51199999≤57600000 := by decide
    have composite : ¬Nat.Prime 51199999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1279999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^9-1)=true := by decide +kernel
    have parity : Odd (14+9:ℕ) := by decide
    have he : ((2:ℕ)^14*5^9-1)=31999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 31999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 10 = (1:ℚ) := by
    have parity : ¬Odd (14+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 11 = (400000000000/399999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^14*5^11-1)=true := by decide +kernel
    have parity : Odd (14+11:ℕ) := by decide
    have he : ((2:ℕ)^14*5^11-1)=799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬799999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 799999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 14 12 = (1:ℚ) := by
    have parity : ¬Odd (14+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 j =
      (41943040000000000000000000000/41943036921184256499240959997:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 4 = (40960000/40959997:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 20479999≤57600000 := by decide
    have prime : Nat.Prime 20479999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have he : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 9 = (1:ℚ) := by
    have parity : ¬Odd (15+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 10 = (160000000000/159999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^10-1)=true := by decide +kernel
    have parity : Odd (15+10:ℕ) := by decide
    have he : ((2:ℕ)^15*5^10-1)=319999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬319999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 319999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 11 = (1:ℚ) := by
    have parity : ¬Odd (15+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 15 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^15*5^12-1)=true := by decide +kernel
    have parity : Odd (15+12:ℕ) := by decide
    have he : ((2:ℕ)^15*5^12-1)=7999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 7999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root16 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 j =
      (16777216000000000000000000000/16777215829344256066662399999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 8191999≤57600000 := by decide
    have composite : ¬Nat.Prime 8191999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 9 = (64000000000/63999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^9-1)=true := by decide +kernel
    have parity : Odd (16+9:ℕ) := by decide
    have he : ((2:ℕ)^16*5^9-1)=127999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 127999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 10 = (1:ℚ) := by
    have parity : ¬Odd (16+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^16*5^11-1)=true := by decide +kernel
    have parity : Odd (16+11:ℕ) := by decide
    have he : ((2:ℕ)^16*5^11-1)=3199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3199999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 16 12 = (1:ℚ) := by
    have parity : ¬Odd (16+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 j =
      (2305843009213693952000000000000000000000000000/2305823945622148556806940591134522778625973347:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 0 = (16777216/16777083:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 131071≤57600000 := by decide
    have prime : Nat.Prime 131071 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 2 = (2949120/2949119:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3276799≤57600000 := by decide
    have prime : Nat.Prime 3276799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have he : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 9 = (1:ℚ) := by
    have parity : ¬Odd (17+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^10-1)=true := by decide +kernel
    have parity : Odd (17+10:ℕ) := by decide
    have he : ((2:ℕ)^17*5^10-1)=1279999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1279999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 11 = (1:ℚ) := by
    have parity : ¬Odd (17+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 17 12 = (16000000000000/15999999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^17*5^12-1)=true := by decide +kernel
    have parity : Odd (17+12:ℕ) := by decide
    have he : ((2:ℕ)^17*5^12-1)=31999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 31999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root18 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 j =
      (70368744177664000000000000000000000000/70368681364042791097407400995905645229:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 1 = (7864320/7864313:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1310719≤57600000 := by decide
    have prime : Nat.Prime 1310719 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^9-1)=true := by decide +kernel
    have parity : Odd (18+9:ℕ) := by decide
    have he : ((2:ℕ)^18*5^9-1)=511999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 511999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 10 = (1:ℚ) := by
    have parity : ¬Odd (18+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 11 = (6400000000000/6399999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^18*5^11-1)=true := by decide +kernel
    have parity : Odd (18+11:ℕ) := by decide
    have he : ((2:ℕ)^18*5^11-1)=12799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 18 12 = (1:ℚ) := by
    have parity : ¬Odd (18+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 j =
      (112589990684262400000000000000000000000000/112589664039684454003269574581775630822851:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 0 = (29360128/29360043:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 524287≤57600000 := by decide
    have prime : Nat.Prime 524287 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have he : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 9 = (1:ℚ) := by
    have parity : ¬Odd (19+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 10 = (2560000000000/2559999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^10-1)=true := by decide +kernel
    have parity : Odd (19+10:ℕ) := by decide
    have he : ((2:ℕ)^19*5^10-1)=5119999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 11 = (1:ℚ) := by
    have parity : ¬Odd (19+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 19 12 = (64000000000000/63999999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^19*5^12-1)=true := by decide +kernel
    have parity : Odd (19+12:ℕ) := by decide
    have he : ((2:ℕ)^19*5^12-1)=127999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 127999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root20 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 j =
      (1048576000000000000000000/1048575999974359040000001:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^9-1)=true := by decide +kernel
    have parity : Odd (20+9:ℕ) := by decide
    have he : ((2:ℕ)^20*5^9-1)=2047999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 10 = (1:ℚ) := by
    have parity : ¬Odd (20+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 11 = (25600000000000/25599999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^20*5^11-1)=true := by decide +kernel
    have parity : Odd (20+11:ℕ) := by decide
    have he : ((2:ℕ)^20*5^11-1)=51199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 20 12 = (1:ℚ) := by
    have parity : ¬Odd (20+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root21 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 j =
      (2748779069440000000000000000000000/2748779065238716678154650255359999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 1 = (1:ℚ) := by
    have parity : ¬Odd (21+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 3 = (1:ℚ) := by
    have parity : ¬Odd (21+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 4 = (655360000/655359999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^4-1)=true := by decide +kernel
    have parity : Odd (21+4:ℕ) := by decide
    have he : ((2:ℕ)^21*5^4-1)=1310719999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1310719999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1310719999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 5 = (1:ℚ) := by
    have parity : ¬Odd (21+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^6-1)=true := by decide +kernel
    have parity : Odd (21+6:ℕ) := by decide
    have he : ((2:ℕ)^21*5^6-1)=32767999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 32767999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 7 = (1:ℚ) := by
    have parity : ¬Odd (21+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 8 = (409600000000/409599999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^8-1)=true := by decide +kernel
    have parity : Odd (21+8:ℕ) := by decide
    have he : ((2:ℕ)^21*5^8-1)=819199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 819199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 9 = (1:ℚ) := by
    have parity : ¬Odd (21+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 10 = (10240000000000/10239999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^10-1)=true := by decide +kernel
    have parity : Odd (21+10:ℕ) := by decide
    have he : ((2:ℕ)^21*5^10-1)=20479999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 11 = (1:ℚ) := by
    have parity : ¬Odd (21+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 21 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^21*5^12-1)=true := by decide +kernel
    have parity : Odd (21+12:ℕ) := by decide
    have he : ((2:ℕ)^21*5^12-1)=511999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 511999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root22 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 j =
      (7036874417766400000000000000000/7036874389847394593184415743999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 0 = (1:ℚ) := by
    have parity : ¬Odd (22+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^1-1)=true := by decide +kernel
    have parity : Odd (22+1:ℕ) := by decide
    have he : ((2:ℕ)^22*5^1-1)=20971519 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 20971519≤57600000 := by decide
    have composite : ¬Nat.Prime 20971519 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 2 = (1:ℚ) := by
    have parity : ¬Odd (22+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 3 = (262144000/262143999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^3-1)=true := by decide +kernel
    have parity : Odd (22+3:ℕ) := by decide
    have he : ((2:ℕ)^22*5^3-1)=524287999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬524287999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 524287999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 4 = (1:ℚ) := by
    have parity : ¬Odd (22+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 5 = (6553600000/6553599999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^5-1)=true := by decide +kernel
    have parity : Odd (22+5:ℕ) := by decide
    have he : ((2:ℕ)^22*5^5-1)=13107199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬13107199999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 13107199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 6 = (1:ℚ) := by
    have parity : ¬Odd (22+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^7-1)=true := by decide +kernel
    have parity : Odd (22+7:ℕ) := by decide
    have he : ((2:ℕ)^22*5^7-1)=327679999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 327679999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 8 = (1:ℚ) := by
    have parity : ¬Odd (22+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 9 = (4096000000000/4095999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^9-1)=true := by decide +kernel
    have parity : Odd (22+9:ℕ) := by decide
    have he : ((2:ℕ)^22*5^9-1)=8191999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 10 = (1:ℚ) := by
    have parity : ¬Odd (22+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^22*5^11-1)=true := by decide +kernel
    have parity : Odd (22+11:ℕ) := by decide
    have he : ((2:ℕ)^22*5^11-1)=204799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 22 12 = (1:ℚ) := by
    have parity : ¬Odd (22+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root23 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 j =
      (175921860444160000000000000000000000/175921858766330854019933798504857599:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 1 = (1:ℚ) := by
    have parity : ¬Odd (23+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 2 = (104857600/104857599:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^2-1)=true := by decide +kernel
    have parity : Odd (23+2:ℕ) := by decide
    have he : ((2:ℕ)^23*5^2-1)=209715199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬209715199≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 209715199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 3 = (1:ℚ) := by
    have parity : ¬Odd (23+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^4-1)=true := by decide +kernel
    have parity : Odd (23+4:ℕ) := by decide
    have he : ((2:ℕ)^23*5^4-1)=5242879999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5242879999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 5242879999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 5 = (1:ℚ) := by
    have parity : ¬Odd (23+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^6-1)=true := by decide +kernel
    have parity : Odd (23+6:ℕ) := by decide
    have he : ((2:ℕ)^23*5^6-1)=131071999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 131071999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 7 = (1:ℚ) := by
    have parity : ¬Odd (23+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 8 = (1638400000000/1638399999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^8-1)=true := by decide +kernel
    have parity : Odd (23+8:ℕ) := by decide
    have he : ((2:ℕ)^23*5^8-1)=3276799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 9 = (1:ℚ) := by
    have parity : ¬Odd (23+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^10-1)=true := by decide +kernel
    have parity : Odd (23+10:ℕ) := by decide
    have he : ((2:ℕ)^23*5^10-1)=81919999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 11 = (1:ℚ) := by
    have parity : ¬Odd (23+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 23 12 = (1024000000000000/1023999999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^23*5^12-1)=true := by decide +kernel
    have parity : Odd (23+12:ℕ) := by decide
    have he : ((2:ℕ)^23*5^12-1)=2047999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root24 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 j =
      (295147905179352825856000000000000000000000000/295147898130768328761703593685900040559656961:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 0 = (1:ℚ) := by
    have parity : ¬Odd (24+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 1 = (41943040/41943039:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^1-1)=true := by decide +kernel
    have parity : Odd (24+1:ℕ) := by decide
    have he : ((2:ℕ)^24*5^1-1)=83886079 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬83886079≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 83886079 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 2 = (1:ℚ) := by
    have parity : ¬Odd (24+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^3-1)=true := by decide +kernel
    have parity : Odd (24+3:ℕ) := by decide
    have he : ((2:ℕ)^24*5^3-1)=2097151999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2097151999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 2097151999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 4 = (1:ℚ) := by
    have parity : ¬Odd (24+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 5 = (26214400000/26214399999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^5-1)=true := by decide +kernel
    have parity : Odd (24+5:ℕ) := by decide
    have he : ((2:ℕ)^24*5^5-1)=52428799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬52428799999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 52428799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 6 = (1:ℚ) := by
    have parity : ¬Odd (24+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 7 = (655360000000/655359999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^7-1)=true := by decide +kernel
    have parity : Odd (24+7:ℕ) := by decide
    have he : ((2:ℕ)^24*5^7-1)=1310719999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1310719999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 1310719999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 8 = (1:ℚ) := by
    have parity : ¬Odd (24+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^9-1)=true := by decide +kernel
    have parity : Odd (24+9:ℕ) := by decide
    have he : ((2:ℕ)^24*5^9-1)=32767999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 32767999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 10 = (1:ℚ) := by
    have parity : ¬Odd (24+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 11 = (409600000000000/409599999999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^24*5^11-1)=true := by decide +kernel
    have parity : Odd (24+11:ℕ) := by decide
    have he : ((2:ℕ)^24*5^11-1)=819199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 819199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 24 12 = (1:ℚ) := by
    have parity : ¬Odd (24+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root25 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 j =
      (10485760000/10485759999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 1 = (1:ℚ) := by
    have parity : ¬Odd (25+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^2-1)=true := by decide +kernel
    have parity : Odd (25+2:ℕ) := by decide
    have he : ((2:ℕ)^25*5^2-1)=838860799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬838860799≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 838860799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 3 = (1:ℚ) := by
    have parity : ¬Odd (25+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 4 = (10485760000/10485759999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^4-1)=true := by decide +kernel
    have parity : Odd (25+4:ℕ) := by decide
    have he : ((2:ℕ)^25*5^4-1)=20971519999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20971519999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 20971519999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 5 = (1:ℚ) := by
    have parity : ¬Odd (25+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^6-1)=true := by decide +kernel
    have parity : Odd (25+6:ℕ) := by decide
    have he : ((2:ℕ)^25*5^6-1)=524287999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬524287999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 524287999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 7 = (1:ℚ) := by
    have parity : ¬Odd (25+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^8-1)=true := by decide +kernel
    have parity : Odd (25+8:ℕ) := by decide
    have he : ((2:ℕ)^25*5^8-1)=13107199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬13107199999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 13107199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 9 = (1:ℚ) := by
    have parity : ¬Odd (25+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^10-1)=true := by decide +kernel
    have parity : Odd (25+10:ℕ) := by decide
    have he : ((2:ℕ)^25*5^10-1)=327679999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 327679999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 11 = (1:ℚ) := by
    have parity : ¬Odd (25+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 25 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^25*5^12-1)=true := by decide +kernel
    have parity : Odd (25+12:ℕ) := by decide
    have he : ((2:ℕ)^25*5^12-1)=8191999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root26 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 j =
      (1152921504606846976000000000000000/1152921504320534148129860091903999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 0 = (1:ℚ) := by
    have parity : ¬Odd (26+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^1-1)=true := by decide +kernel
    have parity : Odd (26+1:ℕ) := by decide
    have he : ((2:ℕ)^26*5^1-1)=335544319 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬335544319≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 335544319 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 2 = (1:ℚ) := by
    have parity : ¬Odd (26+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 3 = (4194304000/4194303999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^3-1)=true := by decide +kernel
    have parity : Odd (26+3:ℕ) := by decide
    have he : ((2:ℕ)^26*5^3-1)=8388607999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8388607999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 8388607999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 4 = (1:ℚ) := by
    have parity : ¬Odd (26+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 5 = (104857600000/104857599999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^5-1)=true := by decide +kernel
    have parity : Odd (26+5:ℕ) := by decide
    have he : ((2:ℕ)^26*5^5-1)=209715199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬209715199999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 209715199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 6 = (1:ℚ) := by
    have parity : ¬Odd (26+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 7 = (2621440000000/2621439999999:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^7-1)=true := by decide +kernel
    have parity : Odd (26+7:ℕ) := by decide
    have he : ((2:ℕ)^26*5^7-1)=5242879999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5242879999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 5242879999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 8 = (1:ℚ) := by
    have parity : ¬Odd (26+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^9-1)=true := by decide +kernel
    have parity : Odd (26+9:ℕ) := by decide
    have he : ((2:ℕ)^26*5^9-1)=131071999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 131071999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 10 = (1:ℚ) := by
    have parity : ¬Odd (26+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMandatoryRootsAt29179Keep ((2:ℕ)^26*5^11-1)=true := by decide +kernel
    have parity : Odd (26+11:ℕ) := by decide
    have he : ((2:ℕ)^26*5^11-1)=3276799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999999999≤57600000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows 26 12 = (1:ℚ) := by
    have parity : ¬Odd (26+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

def rootCaps : List ℚ := [3723144531250000000000/3719759169675044967471, 72500000000000000000000000000/65909992992384433165081371171, 153856000000000000000000000000000000/122690453515536116561664162808168119, 1112064000000000000000000/1087062734020499692807813, 16384000000000/15581557712967, 9062500000000000000000/9062452115428076333163, 6400000000000000000000000000000000/6347368548596660358834924290457849, 512000000000000000000000000000000000000/511395277996086951855756601215534442779, 160000000000000/159987231733461, 81920000000000/81903957952401, 3276800000000000000000000000/3276687691795173999232766877, 13107200000000000000000000000/13106510796592307192032766277, 4173332480000000000000000000000000000/4172797374691547268255303279934370001, 2097152000000000000/2097122533328090527, 41943040000000000000000000000/41943036921184256499240959997, 16777216000000000000000000000/16777215829344256066662399999, 2305843009213693952000000000000000000000000000/2305823945622148556806940591134522778625973347, 70368744177664000000000000000000000000/70368681364042791097407400995905645229, 112589990684262400000000000000000000000000/112589664039684454003269574581775630822851, 1048576000000000000000000/1048575999974359040000001, 2748779069440000000000000000000000/2748779065238716678154650255359999, 7036874417766400000000000000000/7036874389847394593184415743999, 175921860444160000000000000000000000/175921858766330854019933798504857599, 295147905179352825856000000000000000000000000/295147898130768328761703593685900040559656961, 10485760000/10485759999, 1152921504606846976000000000000000/1152921504320534148129860091903999]

private theorem rootRow (i : Fin 26) :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows (i.val+1) j =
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
  · exact root21
  · exact root22
  · exact root23
  · exact root24
  · exact root25
  · exact root26

theorem rootProduct :
    directedRootRectangleSizedAt 26 13 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows =
      ∏ i∈Finset.Icc (1:ℕ) 26, rootCaps[i-1]! := by
  unfold directedRootRectangleSizedAt
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 13, directedRootFilteredFactorAt 57600000 (oddFourDeepChainMandatoryRootsAt29179Keep) oddFourDeepChainMandatoryRootsAt29179Rows (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row


def fullRootBound : ℚ :=
  (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284) *
    ((abundance 3*profileWeight oddFourDeepChainMandatoryRootsAt29179Rows 3)*
      rootCaps.prod*directedRootTailFactor 26 13)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
theorem fullRootBound_le : fullRootBound ≤ (20000221/10000000:ℚ) := by
  decide +kernel

end Erdos1052.ForcedCore.MandatoryRootsAt29179
