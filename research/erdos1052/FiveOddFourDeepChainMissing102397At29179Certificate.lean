import research.erdos1052.FiveOddFourDeepChainAt29179Profile

/-! A rational profile excluding absence of 102397 when 29179 supplies 1459. -/

namespace Erdos1052.ForcedCore

private abbrev oddFourDeepChainMissing102397At29179Gate := oddFourHigh1459Gate 102397
private abbrev oddFourDeepChainMissing102397At29179Edge := oddFourHigh1459Edge 102397
private abbrev oddFourDeepChainMissing102397At29179Keep := oddFourHigh1459KeepAt 102397 19200000

private def oddFourDeepChainMissing102397At29179Rows : List ParentWeight := [
  ⟨3, 0, 1⟩,
  ⟨7, 0, 640000/587841⟩,
  ⟨13, 0, 4160000/4114887⟩,
  ⟨19, 0, 7782400/7469823⟩,
  ⟨31, 0, 5079040/4986099⟩,
  ⟨37, 0, 7577600/7469823⟩,
  ⟨61, 0, 4997120/4986099⟩,
  ⟨73, 0, 7475200/7469823⟩,
  ⟨79, 0, 316/313⟩,
  ⟨103, 0, 4120000/4114887⟩,
  ⟨127, 0, 20320000/20311839⟩,
  ⟨157, 0, 314/313⟩,
  ⟨199, 0, 10188800/10162381⟩,
  ⟨313, 0, 1⟩,
  ⟨397, 31, 10163200/10162381⟩,
  ⟨487, 0, 4986880/4986099⟩,
  ⟨499, 0, 195608/195411⟩,
  ⟨823, 44, 4115000/4114887⟩,
  ⟨997, 195, 195412/195411⟩,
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
  ⟨12703, 42, 10162400/10162381⟩,
  ⟨12799, 45, 6399500/6399489⟩,
  ⟨15991, 0, 23154968/23154153⟩,
  ⟨19477, 0, 4986112/4986099⟩,
  ⟨20479, 12, 8191600/8191569⟩,
  ⟨24979, 0, 38092975/38092197⟩,
  ⟨29179, 0, 7469824/7469823⟩,
  ⟨31249, 0, 31998976/31998435⟩,
  ⟨31981, 0, 23154244/23154153⟩,
  ⟨41149, 7, 4114900/4114887⟩,
  ⟨46687, 0, 1⟩,
  ⟨49957, 0, 76184425/76184394⟩,
  ⟨49999, 12, 1249975/1249973⟩,
  ⟨51199, 187, 9625412/9625411⟩,
  ⟨62497, 0, 31998464/31998435⟩,
  ⟨65839, 12, 10534240/10534227⟩,
  ⟨79999, 37, 5999925/5999923⟩,
  ⟨81919, 6, 2621408/2621403⟩,
  ⟨126949, 0, 20311840/20311839⟩,
  ⟨127849, 0, 20455840/20455839⟩,
  ⟨131071, 23, 3145704/3145703⟩,
  ⟨163819, 0, 32599981/32599980⟩,
  ⟨199399, 48, 9770551/9770550⟩,
  ⟨199999, 48, 9799951/9799950⟩,
  ⟨255847, 0, 46308307/46308306⟩,
  ⟨262111, 0, 8387552/8387535⟩,
  ⟨329191, 24, 8229775/8229774⟩,
  ⟨389539, 0, 24930496/24930495⟩,
  ⟨409579, 1, 8191580/8191569⟩,
  ⟨524221, 0, 8387536/8387535⟩,
  ⟨524287, 1, 10485740/10485729⟩,
  ⟨623263, 0, 2493052/2493051⟩,
  ⟨635149, 5, 10162384/10162381⟩,
  ⟨639949, 9, 6399490/6399489⟩,
  ⟨655351, 3, 2621404/2621403⟩,
  ⟨799999, 12, 10399987/10399986⟩,
  ⟨819157, 9, 8191570/8191569⟩,
  ⟨999979, 1, 4999895/4999892⟩,
  ⟨1048573, 9, 10485730/10485729⟩,
  ⟨1249939, 0, 159992192/159992175⟩,
  ⟨1249999, 1, 9999992/9999987⟩,
  ⟨1310719, 3, 5242876/5242875⟩,
  ⟨1316779, 1, 10534232/10534227⟩,
  ⟨1999957, 4, 9999785/9999784⟩,
  ⟨2497849, 0, 152368789/152368788⟩,
  ⟨2499997, 3, 9999988/9999987⟩,
  ⟨2620927, 0, 10483708/10483707⟩,
  ⟨2633557, 3, 10534228/10534227⟩,
  ⟨3124999, 3, 12499996/12499995⟩,
  ⟨3276799, 2, 9830397/9830396⟩,
  ⟨3999949, 2, 11999847/11999846⟩,
  ⟨4194271, 2, 12582813/12582812⟩,
  ⟨4999999, 1, 9999998/9999997⟩,
  ⟨5081191, 1, 10162382/10162381⟩,
  ⟨5408917, 0, 54089170/54089169⟩,
  ⟨7812499, 1, 15624998/15624997⟩,
  ⟨9999511, 0, 159992176/159992175⟩,
  ⟨12499999, 0, 12499999/12499998⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row0 :
    let r : ParentWeight := ⟨3, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row1 :
    let r : ParentWeight := ⟨7, 0, 640000/587841⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row2 :
    let r : ParentWeight := ⟨13, 0, 4160000/4114887⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row3 :
    let r : ParentWeight := ⟨19, 0, 7782400/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row4 :
    let r : ParentWeight := ⟨31, 0, 5079040/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row5 :
    let r : ParentWeight := ⟨37, 0, 7577600/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row6 :
    let r : ParentWeight := ⟨61, 0, 4997120/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row7 :
    let r : ParentWeight := ⟨73, 0, 7475200/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row8 :
    let r : ParentWeight := ⟨79, 0, 316/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row9 :
    let r : ParentWeight := ⟨103, 0, 4120000/4114887⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row10 :
    let r : ParentWeight := ⟨127, 0, 20320000/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row11 :
    let r : ParentWeight := ⟨157, 0, 314/313⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row12 :
    let r : ParentWeight := ⟨199, 0, 10188800/10162381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row13 :
    let r : ParentWeight := ⟨313, 0, 1⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row14 :
    let r : ParentWeight := ⟨397, 31, 10163200/10162381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row16 :
    let r : ParentWeight := ⟨499, 0, 195608/195411⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row17 :
    let r : ParentWeight := ⟨823, 44, 4115000/4114887⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨997, 195, 195412/195411⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row19 :
    let r : ParentWeight := ⟨1249, 0, 38094500/38092197⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row20 :
    let r : ParentWeight := ⟨1279, 0, 20464000/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row21 :
    let r : ParentWeight := ⟨1459, 0, 7470080/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row22 :
    let r : ParentWeight := ⟨1999, 0, 23156416/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row23 :
    let r : ParentWeight := ⟨2539, 0, 20312000/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row24 :
    let r : ParentWeight := ⟨2557, 0, 20456000/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row25 :
    let r : ParentWeight := ⟨4999, 0, 3004399/3004398⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row26 :
    let r : ParentWeight := ⟨5119, 0, 2047600/2047599⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row27 :
    let r : ParentWeight := ⟨8191, 0, 1630009/1629999⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row28 :
    let r : ParentWeight := ⟨9739, 0, 4986368/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row29 :
    let r : ParentWeight := ⟨12703, 42, 10162400/10162381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row30 :
    let r : ParentWeight := ⟨12799, 45, 6399500/6399489⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row31 :
    let r : ParentWeight := ⟨15991, 0, 23154968/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row32 :
    let r : ParentWeight := ⟨19477, 0, 4986112/4986099⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row33 :
    let r : ParentWeight := ⟨20479, 12, 8191600/8191569⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
private theorem row34 :
    let r : ParentWeight := ⟨24979, 0, 38092975/38092197⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row35 :
    let r : ParentWeight := ⟨29179, 0, 7469824/7469823⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row36 :
    let r : ParentWeight := ⟨31249, 0, 31998976/31998435⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row37 :
    let r : ParentWeight := ⟨31981, 0, 23154244/23154153⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row38 :
    let r : ParentWeight := ⟨41149, 7, 4114900/4114887⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row40 :
    let r : ParentWeight := ⟨49957, 0, 76184425/76184394⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row41 :
    let r : ParentWeight := ⟨49999, 12, 1249975/1249973⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
private theorem row42 :
    let r : ParentWeight := ⟨51199, 187, 9625412/9625411⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
  · exact Or.inl (high1459_edge_of_composite (d:=2251) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_composite (d:=569) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row43 :
    let r : ParentWeight := ⟨62497, 0, 31998464/31998435⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row44 :
    let r : ParentWeight := ⟨65839, 12, 10534240/10534227⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨79999, 37, 5999925/5999923⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row46 :
    let r : ParentWeight := ⟨81919, 6, 2621408/2621403⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
    let r : ParentWeight := ⟨126949, 0, 20311840/20311839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row48 :
    let r : ParentWeight := ⟨127849, 0, 20455840/20455839⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row49 :
    let r : ParentWeight := ⟨131071, 23, 3145704/3145703⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row50 :
    let r : ParentWeight := ⟨163819, 0, 32599981/32599980⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row51 :
    let r : ParentWeight := ⟨199399, 48, 9770551/9770550⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row52 :
    let r : ParentWeight := ⟨199999, 48, 9799951/9799950⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row53 :
    let r : ParentWeight := ⟨255847, 0, 46308307/46308306⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row54 :
    let r : ParentWeight := ⟨262111, 0, 8387552/8387535⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row55 :
    let r : ParentWeight := ⟨329191, 24, 8229775/8229774⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row56 :
    let r : ParentWeight := ⟨389539, 0, 24930496/24930495⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row57 :
    let r : ParentWeight := ⟨409579, 1, 8191580/8191569⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row58 :
    let r : ParentWeight := ⟨524221, 0, 8387536/8387535⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row59 :
    let r : ParentWeight := ⟨524287, 1, 10485740/10485729⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row60 :
    let r : ParentWeight := ⟨623263, 0, 2493052/2493051⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row61 :
    let r : ParentWeight := ⟨635149, 5, 10162384/10162381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
private theorem row62 :
    let r : ParentWeight := ⟨639949, 9, 6399490/6399489⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row63 :
    let r : ParentWeight := ⟨655351, 3, 2621404/2621403⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row64 :
    let r : ParentWeight := ⟨799999, 12, 10399987/10399986⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row65 :
    let r : ParentWeight := ⟨819157, 9, 8191570/8191569⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
private theorem row66 :
    let r : ParentWeight := ⟨999979, 1, 4999895/4999892⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row67 :
    let r : ParentWeight := ⟨1048573, 9, 10485730/10485729⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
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
private theorem row68 :
    let r : ParentWeight := ⟨1249939, 0, 159992192/159992175⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row69 :
    let r : ParentWeight := ⟨1249999, 1, 9999992/9999987⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row70 :
    let r : ParentWeight := ⟨1310719, 3, 5242876/5242875⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row71 :
    let r : ParentWeight := ⟨1316779, 1, 10534232/10534227⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inr (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row72 :
    let r : ParentWeight := ⟨1999957, 4, 9999785/9999784⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row73 :
    let r : ParentWeight := ⟨2497849, 0, 152368789/152368788⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row74 :
    let r : ParentWeight := ⟨2499997, 3, 9999988/9999987⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row75 :
    let r : ParentWeight := ⟨2620927, 0, 10483708/10483707⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row76 :
    let r : ParentWeight := ⟨2633557, 3, 10534228/10534227⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row77 :
    let r : ParentWeight := ⟨3124999, 3, 12499996/12499995⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row78 :
    let r : ParentWeight := ⟨3276799, 2, 9830397/9830396⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row79 :
    let r : ParentWeight := ⟨3999949, 2, 11999847/11999846⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=439) (by decide) (by decide) (by decide))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row80 :
    let r : ParentWeight := ⟨4194271, 2, 12582813/12582812⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row81 :
    let r : ParentWeight := ⟨4999999, 1, 9999998/9999997⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row82 :
    let r : ParentWeight := ⟨5081191, 1, 10162382/10162381⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_composite (d:=1657) (by decide) (by decide) (by decide))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row83 :
    let r : ParentWeight := ⟨5408917, 0, 54089170/54089169⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row84 :
    let r : ParentWeight := ⟨7812499, 1, 15624998/15624997⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  fin_cases i
  · exact Or.inl (high1459_edge_of_gate_false (by decide +kernel))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row85 :
    let r : ParentWeight := ⟨9999511, 0, 159992176/159992175⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem row86 :
    let r : ParentWeight := ⟨12499999, 0, 12499999/12499998⟩
    1≤r.cap ∧ r.cap≤potential r.prime ∧
      (r.prime∉oddFourDeepChainAt29179Special → windowValue (oddFourDeepChainMissing102397At29179Edge r.prime) r.width (profileWeight oddFourDeepChainMissing102397At29179Rows) r.prime≤r.cap) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => ?_⟩
  refine windowValue_le_of_cases (by decide +kernel) (by decide +kernel) ?_
  intro i
  exact Fin.elim0 i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem rowsChecked :
    directedProfileOK oddFourDeepChainAt29179Special oddFourDeepChainMissing102397At29179Edge oddFourDeepChainMissing102397At29179Rows=true := by
  apply List.all_eq_true.mpr
  intro row mem
  simp only [oddFourDeepChainMissing102397At29179Rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root1 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 j =
      (3723144531250000000000/3719759169675044967471:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 1 = (1:ℚ) := by
    have parity : ¬Odd (1+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 3 = (1:ℚ) := by
    have parity : ¬Odd (1+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 4 = (38125000/38092197:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^4-1)=true := by decide +kernel
    have parity : Odd (1+4:ℕ) := by decide
    have he : ((2:ℕ)^1*5^4-1)=1249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249≤19200000 := by decide
    have prime : Nat.Prime 1249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 5 = (1:ℚ) := by
    have parity : ¬Odd (1+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 6 = (6400000/6399687:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^6-1)=true := by decide +kernel
    have parity : Odd (1+6:ℕ) := by decide
    have he : ((2:ℕ)^1*5^6-1)=31249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31249≤19200000 := by decide
    have prime : Nat.Prime 31249 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 7 = (1:ℚ) := by
    have parity : ¬Odd (1+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^8-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 9 = (1:ℚ) := by
    have parity : ¬Odd (1+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^10-1)=true := by decide +kernel
    have parity : Odd (1+10:ℕ) := by decide
    have he : ((2:ℕ)^1*5^10-1)=19531249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬19531249≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 19531249 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 11 = (1:ℚ) := by
    have parity : ¬Odd (1+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 1 12 = (244140625/244140624:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^1*5^12-1)=true := by decide +kernel
    have parity : Odd (1+12:ℕ) := by decide
    have he : ((2:ℕ)^1*5^12-1)=488281249 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬488281249≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 488281249 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root2 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 j =
      (2450000000000000000000000000/2227302989267258781451278009:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 0 = (1:ℚ) := by
    have parity : ¬Odd (2+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 1 = (8192000/7469823:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^1-1)=true := by decide +kernel
    have parity : Odd (2+1:ℕ) := by decide
    have he : ((2:ℕ)^2*5^1-1)=19 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 19≤19200000 := by decide
    have prime : Nat.Prime 19 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 2 = (1:ℚ) := by
    have parity : ¬Odd (2+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 3 = (196000/195411:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^3-1)=true := by decide +kernel
    have parity : Odd (2+3:ℕ) := by decide
    have he : ((2:ℕ)^2*5^3-1)=499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 499≤19200000 := by decide
    have prime : Nat.Prime 499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 4 = (1:ℚ) := by
    have parity : ¬Odd (2+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 6 = (1:ℚ) := by
    have parity : ¬Odd (2+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^7-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 8 = (1:ℚ) := by
    have parity : ¬Odd (2+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 9 = (15625000/15624997:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^9-1)=true := by decide +kernel
    have parity : Odd (2+9:ℕ) := by decide
    have he : ((2:ℕ)^2*5^9-1)=7812499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 7812499≤19200000 := by decide
    have prime : Nat.Prime 7812499 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 10 = (1:ℚ) := by
    have parity : ¬Odd (2+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 11 = (97656250/97656249:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^2*5^11-1)=true := by decide +kernel
    have parity : Odd (2+11:ℕ) := by decide
    have he : ((2:ℕ)^2*5^11-1)=195312499 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬195312499≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 195312499 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 2 12 = (1:ℚ) := by
    have parity : ¬Odd (2+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root3 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 j =
      (7692800000000000000000000000000000/6134521792534769455492040305804953:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 0 = (5120000/4114887:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^0-1)=true := by decide +kernel
    have parity : Odd (3+0:ℕ) := by decide
    have he : ((2:ℕ)^3*5^0-1)=7 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 7≤19200000 := by decide
    have prime : Nat.Prime 7 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 1 = (1:ℚ) := by
    have parity : ¬Odd (3+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 2 = (10240000/10162381:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^2-1)=true := by decide +kernel
    have parity : Odd (3+2:ℕ) := by decide
    have he : ((2:ℕ)^3*5^2-1)=199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199≤19200000 := by decide
    have prime : Nat.Prime 199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 3 = (1:ℚ) := by
    have parity : ¬Odd (3+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 4 = (1502500/1502199:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^4-1)=true := by decide +kernel
    have parity : Odd (3+4:ℕ) := by decide
    have he : ((2:ℕ)^3*5^4-1)=4999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 4999≤19200000 := by decide
    have prime : Nat.Prime 4999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 5 = (1:ℚ) := by
    have parity : ¬Odd (3+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 7 = (1:ℚ) := by
    have parity : ¬Odd (3+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 8 = (2500000/2499999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^8-1)=true := by decide +kernel
    have parity : Odd (3+8:ℕ) := by decide
    have he : ((2:ℕ)^3*5^8-1)=3124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3124999≤19200000 := by decide
    have prime : Nat.Prime 3124999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 9 = (1:ℚ) := by
    have parity : ¬Odd (3+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 10 = (39062500/39062499:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^10-1)=true := by decide +kernel
    have parity : Odd (3+10:ℕ) := by decide
    have he : ((2:ℕ)^3*5^10-1)=78124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬78124999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 78124999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 11 = (1:ℚ) := by
    have parity : ¬Odd (3+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 3 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^3*5^12-1)=true := by decide +kernel
    have parity : Odd (3+12:ℕ) := by decide
    have he : ((2:ℕ)^3*5^12-1)=1953124999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1953124999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1953124999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root4 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 j =
      (92672000000000000000000/90588549089763058461039:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 0 = (1:ℚ) := by
    have parity : ¬Odd (4+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 1 = (320/313:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^1-1)=true := by decide +kernel
    have parity : Odd (4+1:ℕ) := by decide
    have he : ((2:ℕ)^4*5^1-1)=79 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79≤19200000 := by decide
    have prime : Nat.Prime 79 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 2 = (1:ℚ) := by
    have parity : ¬Odd (4+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 3 = (23168000/23154153:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^3-1)=true := by decide +kernel
    have parity : Odd (4+3:ℕ) := by decide
    have he : ((2:ℕ)^4*5^3-1)=1999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1999≤19200000 := by decide
    have prime : Nat.Prime 1999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 4 = (1:ℚ) := by
    have parity : ¬Odd (4+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 5 = (1250000/1249973:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^5-1)=true := by decide +kernel
    have parity : Odd (4+5:ℕ) := by decide
    have he : ((2:ℕ)^4*5^5-1)=49999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 49999≤19200000 := by decide
    have prime : Nat.Prime 49999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 6 = (1:ℚ) := by
    have parity : ¬Odd (4+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 7 = (10000000/9999987:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^7-1)=true := by decide +kernel
    have parity : Odd (4+7:ℕ) := by decide
    have he : ((2:ℕ)^4*5^7-1)=1249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1249999≤19200000 := by decide
    have prime : Nat.Prime 1249999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 8 = (1:ℚ) := by
    have parity : ¬Odd (4+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^9-1)=true := by decide +kernel
    have parity : Odd (4+9:ℕ) := by decide
    have he : ((2:ℕ)^4*5^9-1)=31249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31249999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 31249999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 10 = (1:ℚ) := by
    have parity : ¬Odd (4+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^4*5^11-1)=true := by decide +kernel
    have parity : Odd (4+11:ℕ) := by decide
    have he : ((2:ℕ)^4*5^11-1)=781249999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬781249999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 781249999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 4 12 = (1:ℚ) := by
    have parity : ¬Odd (4+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root5 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 j =
      (32768000000000/31163113763901:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 0 = (5242880/4986099:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^0-1)=true := by decide +kernel
    have parity : Odd (5+0:ℕ) := by decide
    have he : ((2:ℕ)^5*5^0-1)=31 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 31≤19200000 := by decide
    have prime : Nat.Prime 31 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 1 = (1:ℚ) := by
    have parity : ¬Odd (5+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 3 = (1:ℚ) := by
    have parity : ¬Odd (5+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 5 = (1:ℚ) := by
    have parity : ¬Odd (5+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 7 = (1:ℚ) := by
    have parity : ¬Odd (5+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 8 = (6250000/6249999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^8-1)=true := by decide +kernel
    have parity : Odd (5+8:ℕ) := by decide
    have he : ((2:ℕ)^5*5^8-1)=12499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12499999≤19200000 := by decide
    have prime : Nat.Prime 12499999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 9 = (1:ℚ) := by
    have parity : ¬Odd (5+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^10-1)=true := by decide +kernel
    have parity : Odd (5+10:ℕ) := by decide
    have he : ((2:ℕ)^5*5^10-1)=312499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬312499999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 312499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 11 = (1:ℚ) := by
    have parity : ¬Odd (5+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 5 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^5*5^12-1)=true := by decide +kernel
    have parity : Odd (5+12:ℕ) := by decide
    have he : ((2:ℕ)^5*5^12-1)=7812499999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7812499999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 7812499999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root6 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 j =
      (17500000000000000000/17499905184314012571:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 0 = (1:ℚ) := by
    have parity : ¬Odd (6+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 2 = (1:ℚ) := by
    have parity : ¬Odd (6+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 4 = (1:ℚ) := by
    have parity : ¬Odd (6+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 5 = (196000/195999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^5-1)=true := by decide +kernel
    have parity : Odd (6+5:ℕ) := by decide
    have he : ((2:ℕ)^6*5^5-1)=199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 199999≤19200000 := by decide
    have prime : Nat.Prime 199999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 6 = (1:ℚ) := by
    have parity : ¬Odd (6+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 7 = (10000000/9999997:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^7-1)=true := by decide +kernel
    have parity : Odd (6+7:ℕ) := by decide
    have he : ((2:ℕ)^6*5^7-1)=4999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 4999999≤19200000 := by decide
    have prime : Nat.Prime 4999999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 8 = (1:ℚ) := by
    have parity : ¬Odd (6+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 9 = (62500000/62499999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^9-1)=true := by decide +kernel
    have parity : Odd (6+9:ℕ) := by decide
    have he : ((2:ℕ)^6*5^9-1)=124999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬124999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 124999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 10 = (1:ℚ) := by
    have parity : ¬Odd (6+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^6*5^11-1)=true := by decide +kernel
    have parity : Odd (6+11:ℕ) := by decide
    have he : ((2:ℕ)^6*5^11-1)=3124999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3124999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3124999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 6 12 = (1:ℚ) := by
    have parity : ¬Odd (6+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root7 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 j =
      (400000000000000000000000000000000/396710513625020188645139406662799:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 0 = (20480000/20311839:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^0-1)=true := by decide +kernel
    have parity : Odd (7+0:ℕ) := by decide
    have he : ((2:ℕ)^7*5^0-1)=127 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 127≤19200000 := by decide
    have prime : Nat.Prime 127 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 1 = (1:ℚ) := by
    have parity : ¬Odd (7+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 3 = (1:ℚ) := by
    have parity : ¬Odd (7+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 4 = (6000000/5999923:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^4-1)=true := by decide +kernel
    have parity : Odd (7+4:ℕ) := by decide
    have he : ((2:ℕ)^7*5^4-1)=79999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 79999≤19200000 := by decide
    have prime : Nat.Prime 79999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 5 = (1:ℚ) := by
    have parity : ¬Odd (7+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 7 = (1:ℚ) := by
    have parity : ¬Odd (7+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^8-1)=true := by decide +kernel
    have parity : Odd (7+8:ℕ) := by decide
    have he : ((2:ℕ)^7*5^8-1)=49999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬49999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 49999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 9 = (1:ℚ) := by
    have parity : ¬Odd (7+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 10 = (625000000/624999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^10-1)=true := by decide +kernel
    have parity : Odd (7+10:ℕ) := by decide
    have he : ((2:ℕ)^7*5^10-1)=1249999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1249999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1249999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 11 = (1:ℚ) := by
    have parity : ¬Odd (7+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 7 12 = (15625000000/15624999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^7*5^12-1)=true := by decide +kernel
    have parity : Odd (7+12:ℕ) := by decide
    have he : ((2:ℕ)^7*5^12-1)=31249999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31249999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 31249999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root8 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 j =
      (1664000000000000000000000000000000000000/1662034508275077653615937049046550390873:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 0 = (1:ℚ) := by
    have parity : ¬Odd (8+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 1 = (20480000/20455839:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^1-1)=true := by decide +kernel
    have parity : Odd (8+1:ℕ) := by decide
    have he : ((2:ℕ)^8*5^1-1)=1279 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1279≤19200000 := by decide
    have prime : Nat.Prime 1279 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 2 = (1:ℚ) := by
    have parity : ¬Odd (8+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 4 = (1:ℚ) := by
    have parity : ¬Odd (8+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 5 = (5200000/5199993:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^5-1)=true := by decide +kernel
    have parity : Odd (8+5:ℕ) := by decide
    have he : ((2:ℕ)^8*5^5-1)=799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 799999≤19200000 := by decide
    have prime : Nat.Prime 799999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 6 = (1:ℚ) := by
    have parity : ¬Odd (8+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 7 = (10000000/9999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^7-1)=true := by decide +kernel
    have parity : Odd (8+7:ℕ) := by decide
    have he : ((2:ℕ)^8*5^7-1)=19999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬19999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 19999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 8 = (1:ℚ) := by
    have parity : ¬Odd (8+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 9 = (250000000/249999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^9-1)=true := by decide +kernel
    have parity : Odd (8+9:ℕ) := by decide
    have he : ((2:ℕ)^8*5^9-1)=499999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬499999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 499999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 10 = (1:ℚ) := by
    have parity : ¬Odd (8+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 11 = (6250000000/6249999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^8*5^11-1)=true := by decide +kernel
    have parity : Odd (8+11:ℕ) := by decide
    have he : ((2:ℕ)^8*5^11-1)=12499999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12499999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 12499999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 8 12 = (1:ℚ) := by
    have parity : ¬Odd (8+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root9 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 j =
      (640000000000000/639948893600511:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 1 = (1:ℚ) := by
    have parity : ¬Odd (9+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 2 = (6400000/6399489:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^2-1)=true := by decide +kernel
    have parity : Odd (9+2:ℕ) := by decide
    have he : ((2:ℕ)^9*5^2-1)=12799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12799≤19200000 := by decide
    have prime : Nat.Prime 12799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 3 = (1:ℚ) := by
    have parity : ¬Odd (9+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 5 = (1:ℚ) := by
    have parity : ¬Odd (9+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^6-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 7 = (1:ℚ) := by
    have parity : ¬Odd (9+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 8 = (100000000/99999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^8-1)=true := by decide +kernel
    have parity : Odd (9+8:ℕ) := by decide
    have he : ((2:ℕ)^9*5^8-1)=199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬199999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 9 = (1:ℚ) := by
    have parity : ¬Odd (9+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^10-1)=true := by decide +kernel
    have parity : Odd (9+10:ℕ) := by decide
    have he : ((2:ℕ)^9*5^10-1)=4999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬4999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 4999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 11 = (1:ℚ) := by
    have parity : ¬Odd (9+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 9 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^9*5^12-1)=true := by decide +kernel
    have parity : Odd (9+12:ℕ) := by decide
    have he : ((2:ℕ)^9*5^12-1)=124999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬124999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 124999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root10 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 j =
      (81920000000000/81903957952401:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 0 = (1:ℚ) := by
    have parity : ¬Odd (10+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 1 = (2048000/2047599:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^1-1)=true := by decide +kernel
    have parity : Odd (10+1:ℕ) := by decide
    have he : ((2:ℕ)^10*5^1-1)=5119 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 5119≤19200000 := by decide
    have prime : Nat.Prime 5119 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 2 = (1:ℚ) := by
    have parity : ¬Odd (10+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 4 = (1:ℚ) := by
    have parity : ¬Odd (10+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^5-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 6 = (1:ℚ) := by
    have parity : ¬Odd (10+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 7 = (40000000/39999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^7-1)=true := by decide +kernel
    have parity : Odd (10+7:ℕ) := by decide
    have he : ((2:ℕ)^10*5^7-1)=79999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬79999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 79999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 8 = (1:ℚ) := by
    have parity : ¬Odd (10+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^9-1)=true := by decide +kernel
    have parity : Odd (10+9:ℕ) := by decide
    have he : ((2:ℕ)^10*5^9-1)=1999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 10 = (1:ℚ) := by
    have parity : ¬Odd (10+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^10*5^11-1)=true := by decide +kernel
    have parity : Odd (10+11:ℕ) := by decide
    have he : ((2:ℕ)^10*5^11-1)=49999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬49999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 49999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 10 12 = (1:ℚ) := by
    have parity : ¬Odd (10+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root11 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 j =
      (15400960000000000000000000000000000/15400656598895655779956920966374589:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 1 = (1:ℚ) := by
    have parity : ¬Odd (11+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 2 = (9625600/9625411:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^2-1)=true := by decide +kernel
    have parity : Odd (11+2:ℕ) := by decide
    have he : ((2:ℕ)^11*5^2-1)=51199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 51199≤19200000 := by decide
    have prime : Nat.Prime 51199 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 3 = (1:ℚ) := by
    have parity : ¬Odd (11+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^4-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 5 = (1:ℚ) := by
    have parity : ¬Odd (11+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 6 = (16000000/15999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^6-1)=true := by decide +kernel
    have parity : Odd (11+6:ℕ) := by decide
    have he : ((2:ℕ)^11*5^6-1)=31999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 31999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 7 = (1:ℚ) := by
    have parity : ¬Odd (11+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 8 = (400000000/399999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^8-1)=true := by decide +kernel
    have parity : Odd (11+8:ℕ) := by decide
    have he : ((2:ℕ)^11*5^8-1)=799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬799999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 9 = (1:ℚ) := by
    have parity : ¬Odd (11+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^10-1)=true := by decide +kernel
    have parity : Odd (11+10:ℕ) := by decide
    have he : ((2:ℕ)^11*5^10-1)=19999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬19999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 19999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 11 = (1:ℚ) := by
    have parity : ¬Odd (11+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 11 12 = (250000000000/249999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^11*5^12-1)=true := by decide +kernel
    have parity : Odd (11+12:ℕ) := by decide
    have he : ((2:ℕ)^11*5^12-1)=499999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬499999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 499999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root12 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 j =
      (3276800000000000000000000000/3276627599148076824008191569:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 0 = (1:ℚ) := by
    have parity : ¬Odd (12+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 1 = (8192000/8191569:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^1-1)=true := by decide +kernel
    have parity : Odd (12+1:ℕ) := by decide
    have he : ((2:ℕ)^12*5^1-1)=20479 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 20479≤19200000 := by decide
    have prime : Nat.Prime 20479 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 2 = (1:ℚ) := by
    have parity : ¬Odd (12+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^3-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 4 = (1:ℚ) := by
    have parity : ¬Odd (12+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^5-1)=true := by decide +kernel
    have parity : Odd (12+5:ℕ) := by decide
    have he : ((2:ℕ)^12*5^5-1)=12799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 12799999≤19200000 := by decide
    have composite : ¬Nat.Prime 12799999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 6 = (1:ℚ) := by
    have parity : ¬Odd (12+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^7-1)=true := by decide +kernel
    have parity : Odd (12+7:ℕ) := by decide
    have he : ((2:ℕ)^12*5^7-1)=319999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬319999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 319999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 8 = (1:ℚ) := by
    have parity : ¬Odd (12+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 9 = (4000000000/3999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^9-1)=true := by decide +kernel
    have parity : Odd (12+9:ℕ) := by decide
    have he : ((2:ℕ)^12*5^9-1)=7999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 7999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 10 = (1:ℚ) := by
    have parity : ¬Odd (12+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 11 = (100000000000/99999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^12*5^11-1)=true := by decide +kernel
    have parity : Odd (12+11:ℕ) := by decide
    have he : ((2:ℕ)^12*5^11-1)=199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬199999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 12 12 = (1:ℚ) := by
    have parity : ¬Odd (12+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root13 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 j =
      (4173332480000000000000000000000000000/4172797374691547268255303279934370001:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 0 = (1630208/1629999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^0-1)=true := by decide +kernel
    have parity : Odd (13+0:ℕ) := by decide
    have he : ((2:ℕ)^13*5^0-1)=8191 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 8191≤19200000 := by decide
    have prime : Nat.Prime 8191 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 1 = (1:ℚ) := by
    have parity : ¬Odd (13+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 3 = (1:ℚ) := by
    have parity : ¬Odd (13+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^4-1)=true := by decide +kernel
    have parity : Odd (13+4:ℕ) := by decide
    have he : ((2:ℕ)^13*5^4-1)=5119999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 5119999≤19200000 := by decide
    have composite : ¬Nat.Prime 5119999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 5 = (1:ℚ) := by
    have parity : ¬Odd (13+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 6 = (64000000/63999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^6-1)=true := by decide +kernel
    have parity : Odd (13+6:ℕ) := by decide
    have he : ((2:ℕ)^13*5^6-1)=127999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 127999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 7 = (1:ℚ) := by
    have parity : ¬Odd (13+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^8-1)=true := by decide +kernel
    have parity : Odd (13+8:ℕ) := by decide
    have he : ((2:ℕ)^13*5^8-1)=3199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3199999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 9 = (1:ℚ) := by
    have parity : ¬Odd (13+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 10 = (40000000000/39999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^10-1)=true := by decide +kernel
    have parity : Odd (13+10:ℕ) := by decide
    have he : ((2:ℕ)^13*5^10-1)=79999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬79999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 79999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 11 = (1:ℚ) := by
    have parity : ¬Odd (13+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 13 12 = (1000000000000/999999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^13*5^12-1)=true := by decide +kernel
    have parity : Odd (13+12:ℕ) := by decide
    have he : ((2:ℕ)^13*5^12-1)=1999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root14 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 j =
      (26843545600000000000000000/26843165671371692085821403:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 0 = (1:ℚ) := by
    have parity : ¬Odd (14+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 1 = (2621440/2621403:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^1-1)=true := by decide +kernel
    have parity : Odd (14+1:ℕ) := by decide
    have he : ((2:ℕ)^14*5^1-1)=81919 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 81919≤19200000 := by decide
    have prime : Nat.Prime 81919 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 2 = (1:ℚ) := by
    have parity : ¬Odd (14+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^3-1)=true := by decide +kernel
    have parity : Odd (14+3:ℕ) := by decide
    have he : ((2:ℕ)^14*5^3-1)=2047999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 2047999≤19200000 := by decide
    have composite : ¬Nat.Prime 2047999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 4 = (1:ℚ) := by
    have parity : ¬Odd (14+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 5 = (25600000/25599999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^5-1)=true := by decide +kernel
    have parity : Odd (14+5:ℕ) := by decide
    have he : ((2:ℕ)^14*5^5-1)=51199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 51199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 6 = (1:ℚ) := by
    have parity : ¬Odd (14+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^7-1)=true := by decide +kernel
    have parity : Odd (14+7:ℕ) := by decide
    have he : ((2:ℕ)^14*5^7-1)=1279999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1279999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 8 = (1:ℚ) := by
    have parity : ¬Odd (14+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^9-1)=true := by decide +kernel
    have parity : Odd (14+9:ℕ) := by decide
    have he : ((2:ℕ)^14*5^9-1)=31999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 31999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 10 = (1:ℚ) := by
    have parity : ¬Odd (14+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 11 = (400000000000/399999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^14*5^11-1)=true := by decide +kernel
    have parity : Odd (14+11:ℕ) := by decide
    have he : ((2:ℕ)^14*5^11-1)=799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬799999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 799999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 14 12 = (1:ℚ) := by
    have parity : ¬Odd (14+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root15 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 j =
      (10485760000000000000000000000/10485758974296064166410239999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 1 = (1:ℚ) := by
    have parity : ¬Odd (15+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 3 = (1:ℚ) := by
    have parity : ¬Odd (15+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 4 = (10240000/10239999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^4-1)=true := by decide +kernel
    have parity : Odd (15+4:ℕ) := by decide
    have he : ((2:ℕ)^15*5^4-1)=20479999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 20479999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 5 = (1:ℚ) := by
    have parity : ¬Odd (15+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^6-1)=true := by decide +kernel
    have parity : Odd (15+6:ℕ) := by decide
    have he : ((2:ℕ)^15*5^6-1)=511999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 511999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 7 = (1:ℚ) := by
    have parity : ¬Odd (15+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 8 = (6400000000/6399999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^8-1)=true := by decide +kernel
    have parity : Odd (15+8:ℕ) := by decide
    have he : ((2:ℕ)^15*5^8-1)=12799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 9 = (1:ℚ) := by
    have parity : ¬Odd (15+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 10 = (160000000000/159999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^10-1)=true := by decide +kernel
    have parity : Odd (15+10:ℕ) := by decide
    have he : ((2:ℕ)^15*5^10-1)=319999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬319999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 319999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 11 = (1:ℚ) := by
    have parity : ¬Odd (15+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 15 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^15*5^12-1)=true := by decide +kernel
    have parity : Odd (15+12:ℕ) := by decide
    have he : ((2:ℕ)^15*5^12-1)=7999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬7999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 7999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root16 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 j =
      (16777216000000000000000000000/16777215829344256066662399999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 0 = (1:ℚ) := by
    have parity : ¬Odd (16+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 2 = (1:ℚ) := by
    have parity : ¬Odd (16+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^3-1)=true := by decide +kernel
    have parity : Odd (16+3:ℕ) := by decide
    have he : ((2:ℕ)^16*5^3-1)=8191999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 8191999≤19200000 := by decide
    have composite : ¬Nat.Prime 8191999 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_neg composite]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 4 = (1:ℚ) := by
    have parity : ¬Odd (16+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 5 = (102400000/102399999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^5-1)=true := by decide +kernel
    have parity : Odd (16+5:ℕ) := by decide
    have he : ((2:ℕ)^16*5^5-1)=204799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 204799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 6 = (1:ℚ) := by
    have parity : ¬Odd (16+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 7 = (2560000000/2559999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^7-1)=true := by decide +kernel
    have parity : Odd (16+7:ℕ) := by decide
    have he : ((2:ℕ)^16*5^7-1)=5119999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 8 = (1:ℚ) := by
    have parity : ¬Odd (16+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 9 = (64000000000/63999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^9-1)=true := by decide +kernel
    have parity : Odd (16+9:ℕ) := by decide
    have he : ((2:ℕ)^16*5^9-1)=127999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 127999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 10 = (1:ℚ) := by
    have parity : ¬Odd (16+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^16*5^11-1)=true := by decide +kernel
    have parity : Odd (16+11:ℕ) := by decide
    have he : ((2:ℕ)^16*5^11-1)=3199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3199999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3199999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 16 12 = (1:ℚ) := by
    have parity : ¬Odd (16+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root17 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 j =
      (360287970189639680000000000000000000000000000/360284959911786797066130576001548242183494767:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 0 = (3145728/3145703:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^0-1)=true := by decide +kernel
    have parity : Odd (17+0:ℕ) := by decide
    have he : ((2:ℕ)^17*5^0-1)=131071 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 131071≤19200000 := by decide
    have prime : Nat.Prime 131071 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 1 = (1:ℚ) := by
    have parity : ¬Odd (17+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 2 = (2457600/2457599:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^2-1)=true := by decide +kernel
    have parity : Odd (17+2:ℕ) := by decide
    have he : ((2:ℕ)^17*5^2-1)=3276799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 3276799≤19200000 := by decide
    have prime : Nat.Prime 3276799 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 3 = (1:ℚ) := by
    have parity : ¬Odd (17+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^4-1)=true := by decide +kernel
    have parity : Odd (17+4:ℕ) := by decide
    have he : ((2:ℕ)^17*5^4-1)=81919999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 81919999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 5 = (1:ℚ) := by
    have parity : ¬Odd (17+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 6 = (1024000000/1023999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^6-1)=true := by decide +kernel
    have parity : Odd (17+6:ℕ) := by decide
    have he : ((2:ℕ)^17*5^6-1)=2047999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 7 = (1:ℚ) := by
    have parity : ¬Odd (17+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 8 = (25600000000/25599999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^8-1)=true := by decide +kernel
    have parity : Odd (17+8:ℕ) := by decide
    have he : ((2:ℕ)^17*5^8-1)=51199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 9 = (1:ℚ) := by
    have parity : ¬Odd (17+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^10-1)=true := by decide +kernel
    have parity : Odd (17+10:ℕ) := by decide
    have he : ((2:ℕ)^17*5^10-1)=1279999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1279999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1279999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 11 = (1:ℚ) := by
    have parity : ¬Odd (17+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 17 12 = (16000000000000/15999999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^17*5^12-1)=true := by decide +kernel
    have parity : Odd (17+12:ℕ) := by decide
    have he : ((2:ℕ)^17*5^12-1)=31999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬31999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 31999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root18 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 j =
      (1125899906842624000000000000000000000/1125898830241896572656209876172758057:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 0 = (1:ℚ) := by
    have parity : ¬Odd (18+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 1 = (1048576/1048575:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^1-1)=true := by decide +kernel
    have parity : Odd (18+1:ℕ) := by decide
    have he : ((2:ℕ)^18*5^1-1)=1310719 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 1310719≤19200000 := by decide
    have prime : Nat.Prime 1310719 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 2 = (1:ℚ) := by
    have parity : ¬Odd (18+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^3-1)=true := by decide +kernel
    have parity : Odd (18+3:ℕ) := by decide
    have he : ((2:ℕ)^18*5^3-1)=32767999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 32767999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 4 = (1:ℚ) := by
    have parity : ¬Odd (18+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 5 = (409600000/409599999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^5-1)=true := by decide +kernel
    have parity : Odd (18+5:ℕ) := by decide
    have he : ((2:ℕ)^18*5^5-1)=819199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 819199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 6 = (1:ℚ) := by
    have parity : ¬Odd (18+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 7 = (10240000000/10239999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^7-1)=true := by decide +kernel
    have parity : Odd (18+7:ℕ) := by decide
    have he : ((2:ℕ)^18*5^7-1)=20479999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 8 = (1:ℚ) := by
    have parity : ¬Odd (18+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^9-1)=true := by decide +kernel
    have parity : Odd (18+9:ℕ) := by decide
    have he : ((2:ℕ)^18*5^9-1)=511999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 511999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 10 = (1:ℚ) := by
    have parity : ¬Odd (18+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 11 = (6400000000000/6399999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^18*5^11-1)=true := by decide +kernel
    have parity : Odd (18+11:ℕ) := by decide
    have he : ((2:ℕ)^18*5^11-1)=12799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬12799999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 12799999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 18 12 = (1:ℚ) := by
    have parity : ¬Odd (18+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root19 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 j =
      (281474976710656000000000000000000000000000/281474142842646211769470130240221828874271:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 0 = (10485760/10485729:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^0-1)=true := by decide +kernel
    have parity : Odd (19+0:ℕ) := by decide
    have he : ((2:ℕ)^19*5^0-1)=524287 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have small : 524287≤19200000 := by decide
    have prime : Nat.Prime 524287 := by norm_num
    simp only [if_pos parity,he,if_pos small,if_pos prime]
    decide +kernel
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 1 = (1:ℚ) := by
    have parity : ¬Odd (19+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^2-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 3 = (1:ℚ) := by
    have parity : ¬Odd (19+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 4 = (163840000/163839999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^4-1)=true := by decide +kernel
    have parity : Odd (19+4:ℕ) := by decide
    have he : ((2:ℕ)^19*5^4-1)=327679999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 327679999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 5 = (1:ℚ) := by
    have parity : ¬Odd (19+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^6-1)=true := by decide +kernel
    have parity : Odd (19+6:ℕ) := by decide
    have he : ((2:ℕ)^19*5^6-1)=8191999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 7 = (1:ℚ) := by
    have parity : ¬Odd (19+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^8-1)=true := by decide +kernel
    have parity : Odd (19+8:ℕ) := by decide
    have he : ((2:ℕ)^19*5^8-1)=204799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 9 = (1:ℚ) := by
    have parity : ¬Odd (19+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 10 = (2560000000000/2559999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^10-1)=true := by decide +kernel
    have parity : Odd (19+10:ℕ) := by decide
    have he : ((2:ℕ)^19*5^10-1)=5119999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5119999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 5119999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 11 = (1:ℚ) := by
    have parity : ¬Odd (19+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 19 12 = (64000000000000/63999999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^19*5^12-1)=true := by decide +kernel
    have parity : Odd (19+12:ℕ) := by decide
    have he : ((2:ℕ)^19*5^12-1)=127999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬127999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 127999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root20 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 j =
      (1048576000000000000000000/1048575999974359040000001:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 0 = (1:ℚ) := by
    have parity : ¬Odd (20+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^1-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 2 = (1:ℚ) := by
    have parity : ¬Odd (20+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^3-1)=true := by decide +kernel
    have parity : Odd (20+3:ℕ) := by decide
    have he : ((2:ℕ)^20*5^3-1)=131071999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 131071999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 4 = (1:ℚ) := by
    have parity : ¬Odd (20+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 5 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^5-1)=true := by decide +kernel
    have parity : Odd (20+5:ℕ) := by decide
    have he : ((2:ℕ)^20*5^5-1)=3276799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 6 = (1:ℚ) := by
    have parity : ¬Odd (20+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 7 = (40960000000/40959999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^7-1)=true := by decide +kernel
    have parity : Odd (20+7:ℕ) := by decide
    have he : ((2:ℕ)^20*5^7-1)=81919999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 8 = (1:ℚ) := by
    have parity : ¬Odd (20+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^9-1)=true := by decide +kernel
    have parity : Odd (20+9:ℕ) := by decide
    have he : ((2:ℕ)^20*5^9-1)=2047999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 10 = (1:ℚ) := by
    have parity : ¬Odd (20+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 11 = (25600000000000/25599999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^20*5^11-1)=true := by decide +kernel
    have parity : Odd (20+11:ℕ) := by decide
    have he : ((2:ℕ)^20*5^11-1)=51199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬51199999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 51199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 20 12 = (1:ℚ) := by
    have parity : ¬Odd (20+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root21 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 j =
      (2748779069440000000000000000000000/2748779065238716678154650255359999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 1 = (1:ℚ) := by
    have parity : ¬Odd (21+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^2-1)=true := by decide +kernel
    have parity : Odd (21+2:ℕ) := by decide
    have he : ((2:ℕ)^21*5^2-1)=52428799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬52428799≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 52428799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 3 = (1:ℚ) := by
    have parity : ¬Odd (21+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 4 = (655360000/655359999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^4-1)=true := by decide +kernel
    have parity : Odd (21+4:ℕ) := by decide
    have he : ((2:ℕ)^21*5^4-1)=1310719999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1310719999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1310719999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 5 = (1:ℚ) := by
    have parity : ¬Odd (21+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^6-1)=true := by decide +kernel
    have parity : Odd (21+6:ℕ) := by decide
    have he : ((2:ℕ)^21*5^6-1)=32767999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 32767999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 7 = (1:ℚ) := by
    have parity : ¬Odd (21+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 8 = (409600000000/409599999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^8-1)=true := by decide +kernel
    have parity : Odd (21+8:ℕ) := by decide
    have he : ((2:ℕ)^21*5^8-1)=819199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 819199999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 9 = (1:ℚ) := by
    have parity : ¬Odd (21+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 10 = (10240000000000/10239999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^10-1)=true := by decide +kernel
    have parity : Odd (21+10:ℕ) := by decide
    have he : ((2:ℕ)^21*5^10-1)=20479999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20479999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 20479999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 11 = (1:ℚ) := by
    have parity : ¬Odd (21+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 21 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^21*5^12-1)=true := by decide +kernel
    have parity : Odd (21+12:ℕ) := by decide
    have he : ((2:ℕ)^21*5^12-1)=511999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬511999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 511999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root22 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 j =
      (73786976294838206464000000000000000000/73786968965211826482034826047379210241:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 0 = (1:ℚ) := by
    have parity : ¬Odd (22+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 1 = (10485760/10485759:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^1-1)=true := by decide +kernel
    have parity : Odd (22+1:ℕ) := by decide
    have he : ((2:ℕ)^22*5^1-1)=20971519 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20971519≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 20971519 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 2 = (1:ℚ) := by
    have parity : ¬Odd (22+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 3 = (262144000/262143999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^3-1)=true := by decide +kernel
    have parity : Odd (22+3:ℕ) := by decide
    have he : ((2:ℕ)^22*5^3-1)=524287999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬524287999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 524287999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 4 = (1:ℚ) := by
    have parity : ¬Odd (22+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 5 = (6553600000/6553599999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^5-1)=true := by decide +kernel
    have parity : Odd (22+5:ℕ) := by decide
    have he : ((2:ℕ)^22*5^5-1)=13107199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬13107199999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 13107199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 6 = (1:ℚ) := by
    have parity : ¬Odd (22+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 7 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^7-1)=true := by decide +kernel
    have parity : Odd (22+7:ℕ) := by decide
    have he : ((2:ℕ)^22*5^7-1)=327679999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 327679999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 8 = (1:ℚ) := by
    have parity : ¬Odd (22+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 9 = (4096000000000/4095999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^9-1)=true := by decide +kernel
    have parity : Odd (22+9:ℕ) := by decide
    have he : ((2:ℕ)^22*5^9-1)=8191999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 10 = (1:ℚ) := by
    have parity : ¬Odd (22+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^22*5^11-1)=true := by decide +kernel
    have parity : Odd (22+11:ℕ) := by decide
    have he : ((2:ℕ)^22*5^11-1)=204799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬204799999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 204799999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 22 12 = (1:ℚ) := by
    have parity : ¬Odd (22+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root23 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 j =
      (175921860444160000000000000000000000/175921858766330854019933798504857599:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^0-1)=false := by decide +kernel
    simp only [directedRootFilteredFactorAt,keep,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 1 = (1:ℚ) := by
    have parity : ¬Odd (23+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 2 = (104857600/104857599:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^2-1)=true := by decide +kernel
    have parity : Odd (23+2:ℕ) := by decide
    have he : ((2:ℕ)^23*5^2-1)=209715199 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬209715199≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 209715199 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 3 = (1:ℚ) := by
    have parity : ¬Odd (23+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 4 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^4-1)=true := by decide +kernel
    have parity : Odd (23+4:ℕ) := by decide
    have he : ((2:ℕ)^23*5^4-1)=5242879999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5242879999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 5242879999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 5 = (1:ℚ) := by
    have parity : ¬Odd (23+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^6-1)=true := by decide +kernel
    have parity : Odd (23+6:ℕ) := by decide
    have he : ((2:ℕ)^23*5^6-1)=131071999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 131071999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 7 = (1:ℚ) := by
    have parity : ¬Odd (23+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 8 = (1638400000000/1638399999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^8-1)=true := by decide +kernel
    have parity : Odd (23+8:ℕ) := by decide
    have he : ((2:ℕ)^23*5^8-1)=3276799999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 9 = (1:ℚ) := by
    have parity : ¬Odd (23+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^10-1)=true := by decide +kernel
    have parity : Odd (23+10:ℕ) := by decide
    have he : ((2:ℕ)^23*5^10-1)=81919999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬81919999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 81919999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 11 = (1:ℚ) := by
    have parity : ¬Odd (23+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 23 12 = (1024000000000000/1023999999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^23*5^12-1)=true := by decide +kernel
    have parity : Odd (23+12:ℕ) := by decide
    have he : ((2:ℕ)^23*5^12-1)=2047999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2047999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 2047999999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root24 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 j =
      (295147905179352825856000000000000000000000000/295147898130768328761703593685900040559656961:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 0 = (1:ℚ) := by
    have parity : ¬Odd (24+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 1 = (41943040/41943039:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^1-1)=true := by decide +kernel
    have parity : Odd (24+1:ℕ) := by decide
    have he : ((2:ℕ)^24*5^1-1)=83886079 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬83886079≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 83886079 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 2 = (1:ℚ) := by
    have parity : ¬Odd (24+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 3 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^3-1)=true := by decide +kernel
    have parity : Odd (24+3:ℕ) := by decide
    have he : ((2:ℕ)^24*5^3-1)=2097151999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬2097151999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 2097151999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 4 = (1:ℚ) := by
    have parity : ¬Odd (24+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 5 = (26214400000/26214399999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^5-1)=true := by decide +kernel
    have parity : Odd (24+5:ℕ) := by decide
    have he : ((2:ℕ)^24*5^5-1)=52428799999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬52428799999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 52428799999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 6 = (1:ℚ) := by
    have parity : ¬Odd (24+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 7 = (655360000000/655359999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^7-1)=true := by decide +kernel
    have parity : Odd (24+7:ℕ) := by decide
    have he : ((2:ℕ)^24*5^7-1)=1310719999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬1310719999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 1310719999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 8 = (1:ℚ) := by
    have parity : ¬Odd (24+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^9-1)=true := by decide +kernel
    have parity : Odd (24+9:ℕ) := by decide
    have he : ((2:ℕ)^24*5^9-1)=32767999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬32767999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 32767999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 10 = (1:ℚ) := by
    have parity : ¬Odd (24+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 11 = (409600000000000/409599999999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^24*5^11-1)=true := by decide +kernel
    have parity : Odd (24+11:ℕ) := by decide
    have he : ((2:ℕ)^24*5^11-1)=819199999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬819199999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 819199999999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 24 12 = (1:ℚ) := by
    have parity : ¬Odd (24+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root25 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 j =
      (10485760000/10485759999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 0 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^0-1)=true := by decide +kernel
    have parity : Odd (25+0:ℕ) := by decide
    have he : ((2:ℕ)^25*5^0-1)=33554431 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬33554431≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 33554431 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 1 = (1:ℚ) := by
    have parity : ¬Odd (25+1:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 2 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^2-1)=true := by decide +kernel
    have parity : Odd (25+2:ℕ) := by decide
    have he : ((2:ℕ)^25*5^2-1)=838860799 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬838860799≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 838860799 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 3 = (1:ℚ) := by
    have parity : ¬Odd (25+3:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 4 = (10485760000/10485759999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^4-1)=true := by decide +kernel
    have parity : Odd (25+4:ℕ) := by decide
    have he : ((2:ℕ)^25*5^4-1)=20971519999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬20971519999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 20971519999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 5 = (1:ℚ) := by
    have parity : ¬Odd (25+5:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 6 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^6-1)=true := by decide +kernel
    have parity : Odd (25+6:ℕ) := by decide
    have he : ((2:ℕ)^25*5^6-1)=524287999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬524287999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 524287999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 7 = (1:ℚ) := by
    have parity : ¬Odd (25+7:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 8 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^8-1)=true := by decide +kernel
    have parity : Odd (25+8:ℕ) := by decide
    have he : ((2:ℕ)^25*5^8-1)=13107199999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬13107199999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 13107199999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 9 = (1:ℚ) := by
    have parity : ¬Odd (25+9:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 10 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^10-1)=true := by decide +kernel
    have parity : Odd (25+10:ℕ) := by decide
    have he : ((2:ℕ)^25*5^10-1)=327679999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬327679999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 327679999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 11 = (1:ℚ) := by
    have parity : ¬Odd (25+11:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 25 12 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^25*5^12-1)=true := by decide +kernel
    have parity : Odd (25+12:ℕ) := by decide
    have he : ((2:ℕ)^25*5^12-1)=8191999999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8191999999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 8191999999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem root26 :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 j =
      (1152921504606846976000000000000000/1152921504320534148129860091903999:ℚ) := by
  have c0 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 0 = (1:ℚ) := by
    have parity : ¬Odd (26+0:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c1 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 1 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^1-1)=true := by decide +kernel
    have parity : Odd (26+1:ℕ) := by decide
    have he : ((2:ℕ)^26*5^1-1)=335544319 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬335544319≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 335544319 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c2 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 2 = (1:ℚ) := by
    have parity : ¬Odd (26+2:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c3 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 3 = (4194304000/4194303999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^3-1)=true := by decide +kernel
    have parity : Odd (26+3:ℕ) := by decide
    have he : ((2:ℕ)^26*5^3-1)=8388607999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬8388607999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 8388607999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c4 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 4 = (1:ℚ) := by
    have parity : ¬Odd (26+4:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c5 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 5 = (104857600000/104857599999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^5-1)=true := by decide +kernel
    have parity : Odd (26+5:ℕ) := by decide
    have he : ((2:ℕ)^26*5^5-1)=209715199999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬209715199999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 209715199999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c6 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 6 = (1:ℚ) := by
    have parity : ¬Odd (26+6:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c7 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 7 = (2621440000000/2621439999999:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^7-1)=true := by decide +kernel
    have parity : Odd (26+7:ℕ) := by decide
    have he : ((2:ℕ)^26*5^7-1)=5242879999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬5242879999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 5242879999999 = true := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,if_true]
    norm_num [terminalFactor]
  have c8 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 8 = (1:ℚ) := by
    have parity : ¬Odd (26+8:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c9 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 9 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^9-1)=true := by decide +kernel
    have parity : Odd (26+9:ℕ) := by decide
    have he : ((2:ℕ)^26*5^9-1)=131071999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬131071999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 131071999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c10 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 10 = (1:ℚ) := by
    have parity : ¬Odd (26+10:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  have c11 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 11 = (1:ℚ) := by
    have keep : oddFourDeepChainMissing102397At29179Keep ((2:ℕ)^26*5^11-1)=true := by decide +kernel
    have parity : Odd (26+11:ℕ) := by decide
    have he : ((2:ℕ)^26*5^11-1)=3276799999999999 := by norm_num
    unfold directedRootFilteredFactorAt
    rw [if_pos keep]
    unfold directedRootFactorAt
    have large : ¬3276799999999999≤19200000 := by decide
    have permitted : permittedParent 1 ∅ 3276799999999999 = false := by decide +kernel
    simp only [if_pos parity,he,if_neg large,permitted,Bool.false_eq_true,if_false]
  have c12 : directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows 26 12 = (1:ℚ) := by
    have parity : ¬Odd (26+12:ℕ) := by decide
    simp [directedRootFilteredFactorAt,directedRootFactorAt,parity]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]
  all_goals norm_num

private def rootCaps : List ℚ := [3723144531250000000000/3719759169675044967471, 2450000000000000000000000000/2227302989267258781451278009, 7692800000000000000000000000000000/6134521792534769455492040305804953, 92672000000000000000000/90588549089763058461039, 32768000000000/31163113763901, 17500000000000000000/17499905184314012571, 400000000000000000000000000000000/396710513625020188645139406662799, 1664000000000000000000000000000000000000/1662034508275077653615937049046550390873, 640000000000000/639948893600511, 81920000000000/81903957952401, 15400960000000000000000000000000000/15400656598895655779956920966374589, 3276800000000000000000000000/3276627599148076824008191569, 4173332480000000000000000000000000000/4172797374691547268255303279934370001, 26843545600000000000000000/26843165671371692085821403, 10485760000000000000000000000/10485758974296064166410239999, 16777216000000000000000000000/16777215829344256066662399999, 360287970189639680000000000000000000000000000/360284959911786797066130576001548242183494767, 1125899906842624000000000000000000000/1125898830241896572656209876172758057, 281474976710656000000000000000000000000000/281474142842646211769470130240221828874271, 1048576000000000000000000/1048575999974359040000001, 2748779069440000000000000000000000/2748779065238716678154650255359999, 73786976294838206464000000000000000000/73786968965211826482034826047379210241, 175921860444160000000000000000000000/175921858766330854019933798504857599, 295147905179352825856000000000000000000000000/295147898130768328761703593685900040559656961, 10485760000/10485759999, 1152921504606846976000000000000000/1152921504320534148129860091903999]

private theorem rootRow (i : Fin 26) :
    ∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows (i.val+1) j =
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

private theorem rootProduct :
    directedRootRectangleSizedAt 26 13 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows =
      ∏ i∈Finset.Icc (1:ℕ) 26, rootCaps[i-1]! := by
  unfold directedRootRectangleSizedAt
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
  have row := rootRow ⟨i-1,by omega⟩
  change (∏ j∈Finset.range 13, directedRootFilteredFactorAt 19200000 (oddFourDeepChainMissing102397At29179Keep) oddFourDeepChainMissing102397At29179Rows (i-1+1) j) =
    rootCaps[i-1]! at row
  simpa only [show i-1+1=i by omega] using row

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_odd_four_deep_chain_excludes_absence_of_102397_at_29179 {a e : ℕ} {P : Finset ℕ}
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
    (absent : 102397∉P) : False := by
  have aLower := five_odd_four_core_binary_exponent_at_least_37
    (by omega : 0<a) prime balance core
  have slotCap : ∀ s∈oddFourHigh1459Slots,
      abundance s.2*profileWeight oddFourDeepChainMissing102397At29179Rows s.2≤profileWeight oddFourDeepChainMissing102397At29179Rows s.1 := by decide +kernel
  have cap2557 : (526742/526740:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 2557 := by decide +kernel
  have cap2539 : (20312000/20311839:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 2539 := by decide +kernel
  have cap8191 : (1048448/1048446:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 8191 := by decide +kernel
  have cap4999 : (6008798/6008796:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 4999 := by decide +kernel
  have cap5119 : (4095200/4095198:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 5119 := by decide +kernel
  have cap29179 : (14939648/14939646:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 29179 := by decide +kernel
  have cap127849 : (40911680/40911678:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 127849 := by decide +kernel
  have cap126949 : (40623680/40623678:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 126949 := by decide +kernel
  have cap163819 : (65199962/65199960:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 163819 := by decide +kernel
  have cap19477 : (12192602/12192600:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 19477 := by decide +kernel
  have cap389539 : (49860992/49860990:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 389539 := by decide +kernel
  have cap49957 : (25577984/25577982:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 49957 := by decide +kernel
  have cap255847 : (92616614/92616612:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 255847 := by decide +kernel
  have cap623263 : (4986104/4986102:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 623263 := by decide +kernel
  have cap62497 : (4999760/4999758:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 62497 := by decide +kernel
  have cap1249939 : (182491094/182491092:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 1249939 := by decide +kernel
  have cap9999511 : (319984352/319984350:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 9999511 := by decide +kernel
  have cap2497849 : (304737578/304737576:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 2497849 := by decide +kernel
  have cap31981 : (1023392/1023390:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 31981 := by decide +kernel
  have cap262111 : (13105550/13105548:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 262111 := by decide +kernel
  have cap524221 : (16775072/16775070:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 524221 := by decide +kernel
  have cap2620927 : (20967416/20967414:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 2620927 := by decide +kernel
  have cap5408917 : (108178340/108178338:ℚ)≤profileWeight oddFourDeepChainMissing102397At29179Rows 5408917 := by decide +kernel
  have link127849 : abundance 127849*profileWeight oddFourDeepChainMissing102397At29179Rows 127849≤profileWeight oddFourDeepChainMissing102397At29179Rows 2557 :=
    by decide +kernel
  have link126949 : abundance 126949*profileWeight oddFourDeepChainMissing102397At29179Rows 126949≤profileWeight oddFourDeepChainMissing102397At29179Rows 2539 :=
    by decide +kernel
  have link163819 : abundance 163819*profileWeight oddFourDeepChainMissing102397At29179Rows 163819≤profileWeight oddFourDeepChainMissing102397At29179Rows 8191 :=
    by decide +kernel
  have link2557 : abundance 2557*profileWeight oddFourDeepChainMissing102397At29179Rows 2557≤profileWeight oddFourDeepChainMissing102397At29179Rows 1279 :=
    by decide +kernel
  have link2539 : abundance 2539*profileWeight oddFourDeepChainMissing102397At29179Rows 2539≤profileWeight oddFourDeepChainMissing102397At29179Rows 127 :=
    by decide +kernel
  have link9739 : abundance 9739*profileWeight oddFourDeepChainMissing102397At29179Rows 9739≤profileWeight oddFourDeepChainMissing102397At29179Rows 487 :=
    by decide +kernel
  have link19477 : abundance 19477*profileWeight oddFourDeepChainMissing102397At29179Rows 19477≤profileWeight oddFourDeepChainMissing102397At29179Rows 9739 :=
    by decide +kernel
  have link24979 : abundance 24979*profileWeight oddFourDeepChainMissing102397At29179Rows 24979≤profileWeight oddFourDeepChainMissing102397At29179Rows 1249 :=
    by decide +kernel
  have link15991 : abundance 15991*profileWeight oddFourDeepChainMissing102397At29179Rows 15991≤profileWeight oddFourDeepChainMissing102397At29179Rows 1999 :=
    by decide +kernel
  have link31981 : abundance 31981*profileWeight oddFourDeepChainMissing102397At29179Rows 31981≤profileWeight oddFourDeepChainMissing102397At29179Rows 15991 :=
    by decide +kernel
  have link49957 : abundance 49957*profileWeight oddFourDeepChainMissing102397At29179Rows 49957≤profileWeight oddFourDeepChainMissing102397At29179Rows 24979 :=
    by decide +kernel
  have link389539 : abundance 389539*profileWeight oddFourDeepChainMissing102397At29179Rows 389539≤profileWeight oddFourDeepChainMissing102397At29179Rows 19477 :=
    by decide +kernel
  have link623263 : abundance 623263*profileWeight oddFourDeepChainMissing102397At29179Rows 623263≤profileWeight oddFourDeepChainMissing102397At29179Rows 19477 :=
    by decide +kernel
  have link62497 : abundance 62497*profileWeight oddFourDeepChainMissing102397At29179Rows 62497≤profileWeight oddFourDeepChainMissing102397At29179Rows 31249 :=
    by decide +kernel
  have link1249939 : abundance 1249939*profileWeight oddFourDeepChainMissing102397At29179Rows 1249939≤profileWeight oddFourDeepChainMissing102397At29179Rows 62497 :=
    by decide +kernel
  have link29179 : abundance 29179*profileWeight oddFourDeepChainMissing102397At29179Rows 29179≤profileWeight oddFourDeepChainMissing102397At29179Rows 1459 :=
    by decide +kernel
  have link255847 : abundance 255847*profileWeight oddFourDeepChainMissing102397At29179Rows 255847≤profileWeight oddFourDeepChainMissing102397At29179Rows 31981 :=
    by decide +kernel
  have link9999511 : abundance 9999511*profileWeight oddFourDeepChainMissing102397At29179Rows 9999511≤profileWeight oddFourDeepChainMissing102397At29179Rows 1249939 :=
    by decide +kernel
  have link2497849 : abundance 2497849*profileWeight oddFourDeepChainMissing102397At29179Rows 2497849≤profileWeight oddFourDeepChainMissing102397At29179Rows 49957 :=
    by decide +kernel
  have link262111 : abundance 262111*profileWeight oddFourDeepChainMissing102397At29179Rows 262111≤profileWeight oddFourDeepChainMissing102397At29179Rows 8191 :=
    by decide +kernel
  have link524221 : abundance 524221*profileWeight oddFourDeepChainMissing102397At29179Rows 524221≤profileWeight oddFourDeepChainMissing102397At29179Rows 262111 :=
    by decide +kernel
  have link2620927 : abundance 2620927*profileWeight oddFourDeepChainMissing102397At29179Rows 2620927≤profileWeight oddFourDeepChainMissing102397At29179Rows 5119 :=
    by decide +kernel
  have link5408917 : abundance 5408917*profileWeight oddFourDeepChainMissing102397At29179Rows 5408917≤profileWeight oddFourDeepChainMissing102397At29179Rows 4999 :=
    by decide +kernel
  have gap : (1+1/(2:ℚ)^37)*(1+1/(5:ℚ)^284)*((abundance 3*profileWeight oddFourDeepChainMissing102397At29179Rows 3)*
      directedRootRectangleSizedAt 26 13 19200000 oddFourDeepChainMissing102397At29179Keep oddFourDeepChainMissing102397At29179Rows*directedRootTailFactor 26 13) < 2 := by
    rw [rootProduct]
    decide +kernel
  have missingPrime : Nat.Prime 102397 := by
    have limit : Nat.sqrt 102397 < 320 := Nat.sqrt_lt.mpr (by decide)
    have test : ∀ m : Fin 320, 2 ≤ m.val → ¬ m.val ∣ 102397 := by decide +kernel
    exact Nat.prime_def_le_sqrt.mpr ⟨by decide,fun m hm hi => test ⟨m,hi.trans_lt limit⟩ hm⟩
  exact five_odd_four_deep_chain_at29179_excludes (by decide : 2≤19200000) rowsChecked slotCap
    cap2557 cap2539 cap8191 cap4999 cap5119 cap29179 cap127849 cap126949
    cap163819 cap19477 cap389539 cap49957 cap255847 cap623263 cap62497 cap1249939 cap9999511 cap2497849 cap31981 cap262111 cap524221 cap2620927 cap5408917
    link127849 link126949 link163819 link2557 link2539
    link9739 link19477 link24979 link15991 link31981 link49957 link389539 link623263 link62497 link1249939 link29179 link255847 link9999511 link2497849 link262111 link524221 link2620927 link5408917 (by decide : 2 ≤ 26) (by decide : 1 ≤ 13) le_rfl aLower gap prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459
    source127 source997 source1459 source2557 source2539 source8191 source19477 missingPrime (by decide) (by decide) absent

end Erdos1052.ForcedCore
