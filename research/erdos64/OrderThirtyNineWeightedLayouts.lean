import Mathlib

/-! A finite classification of weighted branch layouts with four centers and eight
medium vertices. The row proofs enumerate the center codes in nondecreasing order,
then check relabeling against the six canonical lists. -/

namespace Erdos64Order39Layout

structure Arc where
  source : Nat
  target : Nat
  weight : Nat
  deriving Inhabited, BEq, DecidableEq

/-- Target four is the sentinel for a center with no medium vertices. -/
def possibilities : Array Arc :=
  (((List.range 4).map fun a => Arc.mk a 4 0) ++ (List.range 4).flatMap (fun a =>
    (List.range 4).flatMap (fun b => if a = b then [] else (List.range' 1 3).map fun w => Arc.mk a b w))).toArray

def key (arc : Arc) : Nat := 20 * arc.source + 4 * arc.target + arc.weight

def occupancy (arcs : List Arc) (branch : Nat) : Nat :=
  (arcs.map (fun arc => (if arc.source == branch then 1 else 0) + if arc.target == branch then arc.weight else 0)).sum

def pair (arc : Arc) : Nat × Nat := (min arc.source arc.target, max arc.source arc.target)

def noDuplicates {α : Type} [BEq α] : List α → Bool
  | [] => true
  | head :: rest => !rest.contains head && noDuplicates rest

def admissible (arcs : List Arc) : Bool :=
  (arcs.map Arc.weight).sum == 8 &&
    (List.range 4).all (fun branch => occupancy arcs branch == 3) &&
    noDuplicates ((arcs.filter fun arc => 0 < arc.weight).map pair)

def canonical : List (List Arc) :=
  [[⟨0,4,0⟩, ⟨0,1,2⟩, ⟨0,2,3⟩, ⟨1,3,3⟩],
    [⟨0,4,0⟩, ⟨1,0,2⟩, ⟨1,2,3⟩, ⟨1,3,3⟩],
    [⟨0,1,1⟩, ⟨0,2,2⟩, ⟨0,3,3⟩, ⟨2,1,2⟩],
    [⟨0,1,1⟩, ⟨1,2,2⟩, ⟨1,3,3⟩, ⟨2,0,2⟩],
    [⟨0,1,1⟩, ⟨2,0,2⟩, ⟨2,1,2⟩, ⟨2,3,3⟩],
    [⟨0,1,2⟩, ⟨1,2,2⟩, ⟨2,3,2⟩, ⟨3,0,2⟩]]

def insertKey (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertKey x ys

def sortedKeys (arcs : List Arc) : List Nat := (arcs.map key).foldr insertKey []

def rename (perm : List Nat) (arc : Arc) : Arc :=
  ⟨perm[arc.source]!, if arc.weight = 0 then 4 else perm[arc.target]!, arc.weight⟩

def relabelings : List (List Nat) :=
  [[0, 1, 2, 3],
    [0, 1, 3, 2],
    [0, 2, 1, 3],
    [0, 2, 3, 1],
    [0, 3, 1, 2],
    [0, 3, 2, 1],
    [1, 0, 2, 3],
    [1, 0, 3, 2],
    [1, 2, 0, 3],
    [1, 2, 3, 0],
    [1, 3, 0, 2],
    [1, 3, 2, 0],
    [2, 0, 1, 3],
    [2, 0, 3, 1],
    [2, 1, 0, 3],
    [2, 1, 3, 0],
    [2, 3, 0, 1],
    [2, 3, 1, 0],
    [3, 0, 1, 2],
    [3, 0, 2, 1],
    [3, 1, 0, 2],
    [3, 1, 2, 0],
    [3, 2, 0, 1],
    [3, 2, 1, 0]]

def expected : List (List Nat) := canonical.flatMap fun arcs =>
  relabelings.map fun perm => sortedKeys (arcs.map (rename perm))

def checkPair (i j : Nat) : Bool :=
  let a := possibilities[i]!
  let b := possibilities[j]!
  (List.range' j (40 - j)).all fun k =>
    let c := possibilities[k]!
    let part := a.weight + b.weight + c.weight
    if 5 ≤ part ∧ part ≤ 8 then
      (List.range' k (40 - k)).all fun l =>
        let d := possibilities[l]!
        if part + d.weight = 8 && admissible [a,b,c,d] then expected.contains (sortedKeys [a,b,c,d]) else true
    else true

def checkRow (i : Nat) : Bool :=
  (List.range' i (40 - i)).all (checkPair i)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_0 : checkRow 0 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_1 : checkRow 1 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_2 : checkRow 2 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_3 : checkRow 3 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_4 : checkRow 4 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_5 : checkRow 5 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_6 : checkRow 6 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_7 : checkRow 7 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_8 : checkRow 8 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_9 : checkRow 9 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_10 : checkRow 10 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_11 : checkRow 11 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_12 : checkRow 12 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_13 : checkRow 13 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_14 : checkRow 14 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_15 : checkRow 15 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_16 : checkRow 16 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_17 : checkRow 17 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_18 : checkRow 18 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_19 : checkRow 19 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_20 : checkRow 20 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_21 : checkRow 21 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_22 : checkRow 22 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_23 : checkRow 23 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_24 : checkRow 24 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_25 : checkRow 25 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_26 : checkRow 26 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_27 : checkRow 27 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_28 : checkRow 28 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_29 : checkRow 29 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_30 : checkRow 30 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_31 : checkRow 31 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_32 : checkRow 32 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_33 : checkRow 33 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_34 : checkRow 34 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_35 : checkRow 35 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_36 : checkRow 36 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_37 : checkRow 37 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_38 : checkRow 38 = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem row_39 : checkRow 39 = true := by decide

theorem all_sorted_rows (i : Fin 40) : checkRow i.val = true := by
  fin_cases i
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39

/-- The exhaustive rows cover every admissible layout in nondecreasing arc-code order. -/
theorem admissible_sorted_layout_is_relabeling (i j k l : Fin 40)
    (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (valid : admissible [possibilities[i.1]!, possibilities[j.1]!, possibilities[k.1]!, possibilities[l.1]!] = true) :
    expected.contains (sortedKeys [possibilities[i.1]!, possibilities[j.1]!, possibilities[k.1]!, possibilities[l.1]!]) = true := by
  let a := possibilities[i.1]!
  let b := possibilities[j.1]!
  let c := possibilities[k.1]!
  let d := possibilities[l.1]!
  have ij' : i.1 ≤ j.1 := ij
  have jk' : j.1 ≤ k.1 := jk
  have kl' : k.1 ≤ l.1 := kl
  have jm : j.1 ∈ List.range' i.1 (40 - i.1) := List.mem_range'_1.mpr ⟨ij', by omega⟩
  have km : k.1 ∈ List.range' j.1 (40 - j.1) := List.mem_range'_1.mpr ⟨jk', by omega⟩
  have lm : l.1 ∈ List.range' k.1 (40 - k.1) := List.mem_range'_1.mpr ⟨kl', by omega⟩
  have row := all_sorted_rows i
  have atJ := List.all_eq_true.mp row j.1 jm
  unfold checkPair at atJ
  have atK := List.all_eq_true.mp atJ k.1 km
  have total : a.weight + b.weight + c.weight + d.weight = 8 := by
    unfold admissible at valid
    simp only [Bool.and_eq_true] at valid
    simpa [a, b, c, d, Nat.add_assoc] using valid.1.1
  have dBound : d.weight ≤ 3 := by
    change possibilities[l.1]!.weight ≤ 3
    fin_cases l <;> decide
  have sumRange : 5 ≤ a.weight + b.weight + c.weight ∧ a.weight + b.weight + c.weight ≤ 8 := by omega
  have innerCheck : (List.range' k.1 (40 - k.1)).all (fun m =>
      let e := possibilities[m]!
      if a.weight + b.weight + c.weight + e.weight = 8 && admissible [a,b,c,e]
      then expected.contains (sortedKeys [a,b,c,e]) else true) = true := by
    simpa only [a, b, c, sumRange, true_and, if_true] using atK
  have last := List.all_eq_true.mp innerCheck l.1 lm
  have allValid : ((a.weight + b.weight + c.weight + d.weight = 8) && admissible [a,b,c,d]) = true :=
    by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨total, valid⟩
  simpa only [d, allValid, if_true] using last

theorem admissible_sorted_layout_has_canonical_form (i j k l : Fin 40)
    (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l)
    (valid : admissible [possibilities[i.1]!, possibilities[j.1]!, possibilities[k.1]!, possibilities[l.1]!] = true) :
    ∃ arcs ∈ canonical, ∃ perm ∈ relabelings,
      sortedKeys [possibilities[i.1]!, possibilities[j.1]!, possibilities[k.1]!, possibilities[l.1]!] =
        sortedKeys (arcs.map (rename perm)) := by
  have includes := List.contains_iff_mem.mp (admissible_sorted_layout_is_relabeling i j k l ij jk kl valid)
  obtain ⟨arcs, membership, h⟩ := List.mem_flatMap.mp includes
  obtain ⟨perm, allowed, equality⟩ := List.mem_map.mp h
  exact ⟨arcs, membership, perm, allowed, equality.symm⟩

end Erdos64Order39Layout
