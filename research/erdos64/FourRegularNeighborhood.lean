import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Radius-two neighborhoods in the 4-regular, triangle-free and square-free case. -/

namespace Erdos64

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbors of `parent` other than the root. -/
def branch (root parent : V) : Finset V := (G.neighborFinset parent).erase root

/-- The vertices reached in two steps from the root without returning to it. -/
def secondLayer (root : V) : Finset V :=
  (G.neighborFinset root).biUnion (branch G root)

/-- Vertices at distance greater than two from the root, including those in other components. -/
def outsideRadiusTwo (root : V) : Finset V :=
  Finset.univ \ insert root (G.neighborFinset root ∪ secondLayer G root)

private theorem mem_outsideRadiusTwo_iff {root w : V} :
    w ∈ outsideRadiusTwo G root ↔ w ≠ root ∧ ¬ G.Adj root w ∧ w ∉ secondLayer G root := by
  simp [outsideRadiusTwo, G.mem_neighborFinset]

/-- Neighbors of a vertex in the second layer of a specified root. -/
def outerNeighbors (root w : V) : Finset V := G.neighborFinset w ∩ secondLayer G root

private theorem center_not_mem_secondLayer (root : V) : root ∉ secondLayer G root := by
  simp [secondLayer, branch]

private theorem first_and_second_layers_disjoint
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (root : V) : Disjoint (G.neighborFinset root) (secondLayer G root) := by
  apply Finset.disjoint_left.mpr
  intro y first second
  obtain ⟨parent, near, member⟩ := Finset.mem_biUnion.mp second
  exact noTriangle root parent y
    ((G.mem_neighborFinset _ _).mp near)
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase member))
    ((G.mem_neighborFinset _ _).mp first).symm

theorem distinct_branches_disjoint
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (root : V) : (↑(G.neighborFinset root) : Set V).PairwiseDisjoint (branch G root) := by
  intro a ha b hb different
  apply Finset.disjoint_left.mpr
  intro y inA inB
  obtain ⟨away, nearA⟩ := Finset.mem_erase.mp inA
  have nearB := (Finset.mem_erase.mp inB).2
  have square := noSquare a y b root
    ((G.mem_neighborFinset _ _).mp nearA)
    ((G.mem_neighborFinset _ _).mp nearB).symm
    ((G.mem_neighborFinset _ _).mp hb).symm
    ((G.mem_neighborFinset _ _).mp ha)
  exact square.elim different away


/-- An outside vertex cannot see two leaves of the same branch. -/
theorem neighbor_in_branch_unique
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root parent x y z : V} (away : x ≠ parent)
    (hy : y ∈ branch G root parent) (hz : z ∈ branch G root parent)
    (left : G.Adj x y) (right : G.Adj x z) : y = z := by
  have armY := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hy)
  have armZ := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hz)
  exact (noSquare x y parent z left armY.symm armZ right.symm).resolve_left away

private theorem card_branch (regular : ∀ v, G.degree v = 4)
    {root a : V} (near : G.Adj root a) : (branch G root a).card = 3 := by
  have back : root ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr near.symm
  rw [branch, Finset.card_erase_of_mem back, G.card_neighborFinset_eq_degree, regular]

theorem card_secondLayer
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (root : V) : (secondLayer G root).card = 12 := by
  have branchCard (a : V) (adj : a ∈ G.neighborFinset root) : (branch G root a).card = 3 :=
    card_branch G regular ((G.mem_neighborFinset _ _).mp adj)
  calc
    (secondLayer G root).card = ∑ a ∈ G.neighborFinset root, (branch G root a).card :=
      Finset.card_biUnion (distinct_branches_disjoint G noSquare root)
    _ = ∑ _a ∈ G.neighborFinset root, 3 := Finset.sum_congr rfl branchCard
    _ = 12 := by simp [G.card_neighborFinset_eq_degree, regular]

private theorem radius_two_card
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (root : V) : (insert root (G.neighborFinset root ∪ secondLayer G root)).card = 17 := by
  have notJoined : root ∉ G.neighborFinset root ∪ secondLayer G root := by
    simp [center_not_mem_secondLayer G root]
  rw [Finset.card_insert_of_notMem notJoined,
    Finset.card_union_of_disjoint (first_and_second_layers_disjoint G noTriangle root),
    G.card_neighborFinset_eq_degree, regular, card_secondLayer G regular noSquare root]

private theorem outside_card_add_seventeen
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (root : V) : (outsideRadiusTwo G root).card + 17 = Fintype.card V := by
  unfold outsideRadiusTwo
  rw [← radius_two_card G regular noSquare noTriangle root,
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]

/-- A radius-two neighborhood has the root, four neighbors, and twelve further vertices. -/
theorem four_regular_order_lower_bound [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    17 ≤ Fintype.card V := by
  obtain ⟨root⟩ := ‹Nonempty V›
  exact radius_two_card G regular noSquare noTriangle root ▸ Finset.card_le_univ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem eight_cycle_of_labels (label : Fin 8 → V)
    (injective : Function.Injective label)
    (edges : ∀ i, G.Adj (label i) (label (i+1))) : cycleGraph 8 ⊑ G := by
  refine ⟨⟨⟨label, ?_⟩, injective⟩⟩
  intro i j adj
  rcases (cycleGraph_adj (n := 6)).mp adj with forward | backward
  · have equal : i = j + 1 := sub_eq_iff_eq_add'.mp forward
    subst i
    exact (edges j).symm
  · have equal : j = i + 1 := sub_eq_iff_eq_add'.mp backward
    subst j
    exact edges i

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem eight_cycle_of_path_off_root
    {root a b : V} (ha : G.Adj root a) (hb : G.Adj root b) (hab : a ≠ b)
    (path : Fin 5 ↪ V) (away : ∀ i, path i ≠ root) (off : ∀ i, ¬G.Adj root (path i))
    (chain : ∀ i : Fin 4, G.Adj (path i.castSucc) (path i.succ))
    (start : G.Adj a (path 0)) (finish : G.Adj b (path 4)) : cycleGraph 8 ⊑ G := by
  have awayA (i : Fin 5) : path i ≠ a := fun eq => off i (eq.symm ▸ ha)
  have awayB (i : Fin 5) : path i ≠ b := fun eq => off i (eq.symm ▸ hb)
  let label : Fin 8 → V := ![root, a, path 0, path 1, path 2, path 3, path 4, b]
  have injective : Function.Injective label := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [label, path.injective.eq_iff] at eq ⊢ <;>
      first
      | exact away _ eq
      | exact away _ eq.symm
      | exact awayA _ eq
      | exact awayA _ eq.symm
      | exact awayB _ eq
      | exact awayB _ eq.symm
      | exact hab eq
      | exact hab eq.symm
      | exact ha.ne eq
      | exact ha.ne eq.symm
      | exact hb.ne eq
      | exact hb.ne eq.symm
  have edges (i : Fin 8) : G.Adj (label i) (label (i + 1)) := by
    fin_cases i
    · exact ha
    · exact start
    · exact chain 0
    · exact chain 1
    · exact chain 2
    · exact chain 3
    · exact finish.symm
    · exact hb.symm
  exact eight_cycle_of_labels G label injective edges

/-- A four-edge simple path between distinct branches closes to an eight-cycle through the root. -/
theorem eight_cycle_of_outer_path
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b : V} (ha : G.Adj root a) (hb : G.Adj root b) (hab : a ≠ b)
    (path : Fin 5 ↪ V) (outer : ∀ i, path i ∈ secondLayer G root)
    (chain : ∀ i : Fin 4, G.Adj (path i.castSucc) (path i.succ))
    (start : G.Adj a (path 0)) (finish : G.Adj b (path 4)) : cycleGraph 8 ⊑ G := by
  apply eight_cycle_of_path_off_root G ha hb hab path ?_ ?_ chain start finish
  · intro i eq
    exact center_not_mem_secondLayer G root (eq ▸ outer i)
  · intro i adj
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr adj) (outer i)

/-- A path visiting all four branches gives an eight-cycle if its first vertex has another
neighbor in the third branch. -/
theorem eight_cycle_of_four_branches
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root : V} (parents : Fin 4 ↪ V) (leaves : Fin 4 → V)
    (near : ∀ i, G.Adj root (parents i))
    (arm : ∀ i, leaves i ∈ branch G root (parents i))
    (chain : ∀ i : Fin 3, G.Adj (leaves i.castSucc) (leaves i.succ))
    {extra : V} (extraArm : extra ∈ branch G root (parents 2))
    (extraEdge : G.Adj (leaves 0) extra) : cycleGraph 8 ⊑ G := by
  have parentMem (i : Fin 4) : parents i ∈ G.neighborFinset root :=
    (G.mem_neighborFinset _ _).mpr (near i)
  have disjoint {i j : Fin 4} (different : i ≠ j) :
      Disjoint (branch G root (parents i)) (branch G root (parents j)) :=
    distinct_branches_disjoint G noSquare root (parentMem i) (parentMem j)
      (fun eq => different (parents.injective eq))
  have leafInj : Function.Injective leaves := by
    intro i j eq
    by_contra different
    exact Finset.disjoint_left.mp (disjoint different) (arm i) (eq.symm ▸ arm j)
  have extraAway (i : Fin 4) : extra ≠ leaves i := by
    intro equal
    by_cases same : i = 2
    · subst i
      have chosen : G.Adj (leaves 0) (leaves 2) := equal ▸ extraEdge
      exact noTriangle (leaves 0) (leaves 1) (leaves 2) (chain 0) (chain 1) chosen.symm
    · exact Finset.disjoint_left.mp (disjoint (fun reversed => same reversed.symm)) extraArm (equal.symm ▸ arm i)
  let labels : Fin 5 → V := ![extra, leaves 0, leaves 1, leaves 2, leaves 3]
  let path : Fin 5 ↪ V := ⟨labels, by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp [labels, leafInj.eq_iff] at equal ⊢ <;>
      first
      | exact extraAway _ equal
      | exact extraAway _ equal.symm⟩
  have outer (i : Fin 5) : path i ∈ secondLayer G root := by
    have present (i : Fin 4) : leaves i ∈ secondLayer G root :=
      Finset.mem_biUnion.mpr ⟨parents i, parentMem i, arm i⟩
    fin_cases i
    · exact Finset.mem_biUnion.mpr ⟨parents 2, parentMem 2, extraArm⟩
    · exact present 0
    · exact present 1
    · exact present 2
    · exact present 3
  have pathChain (i : Fin 4) : G.Adj (path i.castSucc) (path i.succ) := by
    fin_cases i
    · exact extraEdge.symm
    · exact chain 0
    · exact chain 1
    · exact chain 2
  exact eight_cycle_of_outer_path G noTriangle (near 2) (near 3)
    (fun eq => (by decide : (2 : Fin 4) ≠ 3) (parents.injective eq)) path outer pathChain
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase extraArm))
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (arm 3)))


/-- Two cross-branch edges incident to different leaves of the middle branch force a cycle of
length eight when their other endpoints lie in distinct branches. -/
theorem eight_cycle_of_split_branch
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b c u x y v : V}
    (ha : G.Adj root a) (hb : G.Adj root b) (hc : G.Adj root c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : u ∈ branch G root a) (hx : x ∈ branch G root b)
    (hy : y ∈ branch G root b) (hv : v ∈ branch G root c)
    (hxy : x ≠ y) (left : G.Adj u x) (right : G.Adj y v) : cycleGraph 8 ⊑ G := by
  have member {parent z : V} (near : G.Adj root parent) (arm : z ∈ branch G root parent) :
      z ∈ secondLayer G root :=
    Finset.mem_biUnion.mpr ⟨parent, (G.mem_neighborFinset _ _).mpr near, arm⟩
  have branchNe {p q z w : V} (hp : G.Adj root p) (hq : G.Adj root q) (hpq : p ≠ q)
      (hz : z∈branch G root p) (hw : w∈branch G root q) : z ≠ w := by
    have disjoint := distinct_branches_disjoint G noSquare root
      ((G.mem_neighborFinset _ _).mpr hp) ((G.mem_neighborFinset _ _).mpr hq) hpq
    intro eq
    exact Finset.disjoint_left.mp disjoint hz (eq.symm ▸ hw)
  have rootAway {z : V} (h : z ∈ secondLayer G root) : root ≠ z := by
    intro eq
    exact center_not_mem_secondLayer G root (eq.symm ▸ h)
  have parentAway {p z : V} (near : G.Adj root p) (h : z ∈ secondLayer G root) : p ≠ z := by
    intro eq
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr near) (eq.symm ▸ h)
  have ou := member ha hu
  have ox := member hb hx
  have oy := member hb hy
  have ov := member hc hv
  have parentsNe : root ≠ a ∧ root ≠ b ∧ root ≠ c := ⟨ha.ne, hb.ne, hc.ne⟩
  have ouAway : root ≠ u ∧ a ≠ u ∧ b ≠ u ∧ c ≠ u :=
    ⟨rootAway ou, parentAway ha ou, parentAway hb ou, parentAway hc ou⟩
  have oxAway : root ≠ x ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x :=
    ⟨rootAway ox, parentAway ha ox, parentAway hb ox, parentAway hc ox⟩
  have oyAway : root ≠ y ∧ a ≠ y ∧ b ≠ y ∧ c ≠ y :=
    ⟨rootAway oy, parentAway ha oy, parentAway hb oy, parentAway hc oy⟩
  have ovAway : root ≠ v ∧ a ≠ v ∧ b ≠ v ∧ c ≠ v :=
    ⟨rootAway ov, parentAway ha ov, parentAway hb ov, parentAway hc ov⟩
  have leafNe : u ≠ x ∧ u ≠ y ∧ u ≠ v ∧ x ≠ v ∧ y ≠ v :=
    ⟨branchNe ha hb hab hu hx, branchNe ha hb hab hu hy, branchNe ha hc hac hu hv,
      branchNe hb hc hbc hx hv, branchNe hb hc hbc hy hv⟩
  let labels : Fin 8 → V := ![root, a, u, x, b, y, v, c]
  have injective : Function.Injective labels := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [labels] at eq ⊢ <;> grind only
  have next (i : Fin 8) : G.Adj (labels i) (labels (i+1)) := by
    have arm {p z : V} (h : z ∈ branch G root p) : G.Adj p z :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h)
    fin_cases i
    · exact ha
    · exact arm hu
    · exact left
    · exact (arm hx).symm
    · exact arm hy
    · exact right
    · exact (arm hv).symm
    · exact hc.symm
  exact eight_cycle_of_labels G labels injective next

/-- Ordered adjacent pairs with source in `s` and target in `t`. -/
def edgesBetween (s t : Finset V) : Finset (V × V) :=
  (s ×ˢ t).filter (fun e => G.Adj e.1 e.2)

/-- Without an eight-cycle, at most three edges from any one branch remain in the second layer. -/
theorem branch_to_outer_edges_le_three
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root a : V} (ha : G.Adj root a) :
    (edgesBetween G (branch G root a) (secondLayer G root)).card ≤ 3 := by
  classical
  let sources := branch G root a
  let otherParents := (G.neighborFinset root).erase a
  let edges := edgesBetween G sources (secondLayer G root)
  have near : a ∈ G.neighborFinset root := (G.mem_neighborFinset _ _).mpr ha
  have sourcesCard : sources.card = 3 := card_branch G regular ha
  have parentsCard : otherParents.card = 3 := by
    change ((G.neighborFinset root).erase a).card = 3
    rw [Finset.card_erase_of_mem near, G.card_neighborFinset_eq_degree, regular]
  have fromEdge (e : ↥edges) : e.1.1 ∈ sources ∧ e.1.2 ∈ secondLayer G root ∧ G.Adj e.1.1 e.1.2 := by
    simpa [edges, edgesBetween, and_assoc] using e.2
  have adjacentToParent {p z : V} (h : z ∈ branch G root p) : G.Adj p z :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h)
  have parentExists (e : ↥edges) :
      ∃ b ∈ otherParents, e.1.2 ∈ branch G root b := by
    obtain ⟨b, first, second⟩ := Finset.mem_biUnion.mp (fromEdge e).2.1
    have different : b ≠ a := by
      intro eq
      subst b
      exact noTriangle a e.1.1 e.1.2 (adjacentToParent (fromEdge e).1) (fromEdge e).2.2
        (adjacentToParent second).symm
    exact ⟨b, Finset.mem_erase.mpr ⟨different, first⟩, second⟩
  let parent (e : ↥edges) := Classical.choose (parentExists e)
  have parentData (e : ↥edges) :
      parent e ∈ otherParents ∧ e.1.2 ∈ branch G root (parent e) :=
    Classical.choose_spec (parentExists e)
  have parentNear (e : ↥edges) : G.Adj root (parent e) :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase (parentData e).1)
  have sourceNeParent (e f : ↥edges) : e.1.1 ≠ parent f := by
    have sourceInOuter : e.1.1 ∈ secondLayer G root :=
      Finset.mem_biUnion.mpr ⟨a, near, (fromEdge e).1⟩
    intro eq
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr (parentNear f)) (eq ▸ sourceInOuter)
  have equalEdges (e f : ↥edges) (sameSource : e.1.1 = f.1.1)
      (sameParent : parent e = parent f) : e = f := by
    have sameTarget := neighbor_in_branch_unique G noSquare (sourceNeParent e e)
      (parentData e).2 (sameParent.symm ▸ (parentData f).2) (fromEdge e).2.2
      (sameSource.symm ▸ (fromEdge f).2.2)
    exact Subtype.ext (Prod.ext sameSource sameTarget)
  have sameSource (e f : ↥edges) (different : parent e ≠ parent f) : e.1.1 = f.1.1 := by
    by_contra separate
    have eNotMiddle := (Finset.mem_erase.mp (parentData e).1).1
    have fNotMiddle := (Finset.mem_erase.mp (parentData f).1).1
    exact noEight (eight_cycle_of_split_branch G noSquare noTriangle (parentNear e) ha (parentNear f)
      eNotMiddle different fNotMiddle.symm (parentData e).2 (fromEdge e).1 (fromEdge f).1
      (parentData f).2 separate (fromEdge e).2.2.symm (fromEdge f).2.2)
  change edges.card ≤ 3
  by_cases shared : ∀ e f : ↥edges, parent e = parent f
  · let toSource (e : ↥edges) : ↥sources := ⟨e.1.1, (fromEdge e).1⟩
    have injective : Function.Injective toSource :=
      fun e f eq => equalEdges e f (congrArg Subtype.val eq) (shared e f)
    simpa [sourcesCard] using Fintype.card_le_of_injective toSource injective
  · obtain ⟨e, notShared⟩ := not_forall.mp shared
    obtain ⟨f, different⟩ := not_forall.mp notShared
    have allUse (g : ↥edges) : g.1.1 = e.1.1 := by
      by_cases equal : parent g = parent e
      · have other : parent g ≠ parent f := fun eq => different (equal.symm.trans eq)
        exact (sameSource g f other).trans (sameSource e f different).symm
      · exact sameSource g e equal
    let toParent (g : ↥edges) : ↥otherParents := ⟨parent g, (parentData g).1⟩
    have injective : Function.Injective toParent := fun g h eq =>
      equalEdges g h ((allUse g).trans (allUse h).symm) (congrArg Subtype.val eq)
    simpa [parentsCard] using Fintype.card_le_of_injective toParent injective

private theorem card_edgesBetween (s t : Finset V) :
    (edgesBetween G s t).card = ∑ x ∈ s, (G.neighborFinset x ∩ t).card := by
  have source (e : V × V) (h : e ∈ edgesBetween G s t) : e.1 ∈ s :=
    (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := s) source]
  apply Finset.sum_congr rfl
  intro x hx
  have fiber : (edgesBetween G s t).filter (fun e => e.1 = x) =
      {x} ×ˢ (G.neighborFinset x ∩ t) := by
    ext ⟨p,q⟩
    simp only [edgesBetween, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨⟨_, inT⟩, near⟩, equal⟩
      exact ⟨equal, equal ▸ near, inT⟩
    · rintro ⟨rfl, near, hq⟩
      exact ⟨⟨⟨hx, hq⟩, near⟩, rfl⟩
  rw [fiber, Finset.card_product, Finset.card_singleton, one_mul]

omit [Fintype V] [DecidableEq V] in
private theorem swap_card_edgesBetween (s t : Finset V) :
    (edgesBetween G s t).card = (edgesBetween G t s).card := by
  have swap : (edgesBetween G t s).map (Equiv.prodComm V V).toEmbedding = edgesBetween G s t := by
    ext ⟨x,y⟩
    simp [edgesBetween, Finset.mem_map_equiv, G.adj_comm, and_comm]
  rw [← swap, Finset.card_map]

/-- There are at most twelve ordered edges in the second layer when the short cycles are absent. -/
theorem outer_edges_card_le_twelve
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (root : V) :
    (edgesBetween G (secondLayer G root) (secondLayer G root)).card ≤ 12 := by
  rw [card_edgesBetween]
  calc
    _ = ∑ a ∈ G.neighborFinset root, ∑ x ∈ branch G root a,
        (G.neighborFinset x ∩ secondLayer G root).card :=
      Finset.sum_biUnion (distinct_branches_disjoint G noSquare root)
    _ ≤ ∑ _a ∈ G.neighborFinset root, 3 := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← card_edgesBetween]
      exact branch_to_outer_edges_le_three G regular noSquare noTriangle noEight
        ((G.mem_neighborFinset _ _).mp ha)
    _ = 12 := by simp [G.card_neighborFinset_eq_degree, regular]

private theorem external_edges_lower_bound
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G)
    (root : V) :
    24 ≤ (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card := by
  let near := G.neighborFinset root
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  have layersDisjoint : Disjoint near outer := first_and_second_layers_disjoint G noTriangle root
  have outerCard : outer.card = 12 := card_secondLayer G regular noSquare root
  have nearDegree (x : V) (hx : x ∈ outer) : (G.neighborFinset x ∩ near).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨xa, nearA⟩ := Finset.mem_inter.mp ha
    obtain ⟨xb, nearB⟩ := Finset.mem_inter.mp hb
    have xNotRoot : x ≠ root := by
      intro eq
      subst x
      exact center_not_mem_secondLayer G root hx
    have armA : x ∈ branch G root a :=
      Finset.mem_erase.mpr ⟨xNotRoot, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xa).symm⟩
    have armB : x ∈ branch G root b :=
      Finset.mem_erase.mpr ⟨xNotRoot, (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp xb).symm⟩
    by_contra distinct
    exact Finset.disjoint_left.mp
      (distinct_branches_disjoint G noSquare root nearA nearB distinct) armA armB
  have degrees (x : V) (hx : x ∈ outer) :
      4 ≤ 1 + (G.neighborFinset x ∩ outer).card + (G.neighborFinset x ∩ outside).card := by
    have cover : G.neighborFinset x ⊆
        ((G.neighborFinset x ∩ near) ∪ (G.neighborFinset x ∩ outer)) ∪
          (G.neighborFinset x ∩ outside) := by
      intro y hy
      by_cases first : y ∈ near
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, first⟩))
      by_cases second : y ∈ outer
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, second⟩))
      have yNotRoot : y ≠ root := by
        intro eq
        subst y
        exact Finset.disjoint_left.mp layersDisjoint
          ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy).symm) hx
      have out : y ∈ outside := (mem_outsideRadiusTwo_iff G).mpr
        ⟨yNotRoot, fun adj => first ((G.mem_neighborFinset _ _).mpr adj), second⟩
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy, out⟩)
    have fit := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have join := Finset.card_union_le (G.neighborFinset x ∩ near) (G.neighborFinset x ∩ outer)
    rw [G.card_neighborFinset_eq_degree, regular] at fit
    have bound := nearDegree x hx
    omega
  have demand : 48 ≤ 12 + (edgesBetween G outer outer).card + (edgesBetween G outer outside).card := by
    rw [card_edgesBetween, card_edgesBetween]
    calc
      _ = ∑ _x ∈ outer, 4 := by simp [outerCard]
      _ ≤ ∑ x ∈ outer, (1 + (G.neighborFinset x ∩ outer).card +
          (G.neighborFinset x ∩ outside).card) := Finset.sum_le_sum degrees
      _ = _ := by simp [Finset.sum_add_distrib, outerCard]
  have internal := outer_edges_card_le_twelve G regular noSquare noTriangle noEight root
  change (edgesBetween G outer outer).card ≤ 12 at internal
  change 24 ≤ (edgesBetween G outer outside).card
  omega

/-- In this branch, any graph without an eight-cycle has at least twenty-three vertices. -/
theorem four_regular_no_eight_order_lower_bound [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 23 ≤ Fintype.card V := by
  obtain ⟨root⟩ := ‹Nonempty V›
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  have demand : 24 ≤ (edgesBetween G outer outside).card :=
    external_edges_lower_bound G regular noSquare noTriangle noEight root
  have capacity : (edgesBetween G outer outside).card ≤ 4 * outside.card := by
    rw [swap_card_edgesBetween G outer outside, card_edgesBetween]
    calc
      _ ≤ ∑ _x ∈ outside, 4 := by
        apply Finset.sum_le_sum
        intro x _
        simpa [G.card_neighborFinset_eq_degree, regular] using
          Finset.card_le_card (Finset.inter_subset_left :
            G.neighborFinset x ∩ outer ⊆ G.neighborFinset x)
      _ = _ := by simp [Nat.mul_comm]
  have partition : outside.card + 17 = Fintype.card V :=
    outside_card_add_seventeen G regular noSquare noTriangle root
  omega

theorem eight_cycle_for_order_le_twenty_two [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 22) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_lower_bound G regular noSquare noTriangle absent
  omega

private theorem outside_vertex_sees_at_most_one_in_branch
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root w a : V} (ext : w ∈ outsideRadiusTwo G root) (near : G.Adj root a) :
    (outerNeighbors G root w ∩ branch G root a).card ≤ 1 := by
  have separate : w ≠ a := fun eq => ((mem_outsideRadiusTwo_iff G).mp ext).2.1 (eq.symm ▸ near)
  apply Finset.card_le_one.mpr
  intro y hy z hz
  obtain ⟨inY, inBranchY⟩ := Finset.mem_inter.mp hy
  obtain ⟨inZ, inBranchZ⟩ := Finset.mem_inter.mp hz
  exact neighbor_in_branch_unique G noSquare separate inBranchY inBranchZ
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp inY).1)
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp inZ).1)

/-- Two exterior vertices sharing a second-layer neighbor force an eight-cycle if one sees at
least three second-layer vertices and the other sees at least two. -/
theorem eight_cycle_of_shared_exterior_neighbor
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root p q leaf : V} (outsideP : p ∈ outsideRadiusTwo G root)
    (outsideQ : q ∈ outsideRadiusTwo G root) (different : p ≠ q)
    (atP : leaf ∈ outerNeighbors G root p) (atQ : leaf ∈ outerNeighbors G root q)
    (manyP : 3 ≤ (outerNeighbors G root p).card)
    (manyQ : 2 ≤ (outerNeighbors G root q).card) : cycleGraph 8 ⊑ G := by
  have qBigger : ({leaf} : Finset V).card < (outerNeighbors G root q).card := by
    simp only [Finset.card_singleton]
    omega
  obtain ⟨z, inQ, zDifferent⟩ := Finset.exists_mem_notMem_of_card_lt_card qBigger
  have zNotLeaf : z ≠ leaf := by simpa using zDifferent
  have outerZ := (Finset.mem_inter.mp inQ).2
  obtain ⟨c, cNear, inC⟩ := Finset.mem_biUnion.mp outerZ
  have nearC := (G.mem_neighborFinset _ _).mp cNear
  let excluded := insert leaf (outerNeighbors G root p ∩ branch G root c)
  have fewExcluded : excluded.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (outside_vertex_sees_at_most_one_in_branch G noSquare outsideP nearC) 1)
  obtain ⟨u, inP, notExcluded⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show excluded.card < (outerNeighbors G root p).card by omega)
  have uNotLeaf : u ≠ leaf := fun eq => notExcluded (Finset.mem_insert.mpr (Or.inl eq))
  have notC : u ∉ branch G root c := fun h => notExcluded
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨inP, h⟩)))
  have uNotZ : u ≠ z := fun eq => notC (eq.symm ▸ inC)
  have outerU := (Finset.mem_inter.mp inP).2
  obtain ⟨a, aNear, inA⟩ := Finset.mem_biUnion.mp outerU
  have nearA := (G.mem_neighborFinset _ _).mp aNear
  have parentsDistinct : a ≠ c := fun eq => notC (eq ▸ inA)
  have outerLeaf := (Finset.mem_inter.mp atP).2
  obtain ⟨pRoot, pNear, pOuter⟩ := (mem_outsideRadiusTwo_iff G).mp outsideP
  obtain ⟨qRoot, qNear, qOuter⟩ := (mem_outsideRadiusTwo_iff G).mp outsideQ
  let labels : Fin 5 → V := ![u, p, leaf, q, z]
  let path : Fin 5 ↪ V := ⟨labels, by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [labels] at eq ⊢ <;> grind only⟩
  have outerAvoidsRoot {w : V} (hw : w ∈ secondLayer G root) : w ≠ root := by
    intro eq
    exact center_not_mem_secondLayer G root (eq ▸ hw)
  have outerAvoidsNeighbors {w : V} (hw : w ∈ secondLayer G root) : ¬G.Adj root w := by
    intro adj
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr adj) hw
  have chain (i : Fin 4) : G.Adj (path i.castSucc) (path i.succ) := by
    have adjacent {a b : V} (h : b ∈ outerNeighbors G root a) : G.Adj a b :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1
    fin_cases i
    · exact (adjacent inP).symm
    · exact adjacent atP
    · exact (adjacent atQ).symm
    · exact adjacent inQ
  apply eight_cycle_of_path_off_root G nearA nearC parentsDistinct path ?_ ?_ chain
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase inA))
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase inC))
  · intro i
    fin_cases i
    · exact outerAvoidsRoot outerU
    · exact pRoot
    · exact outerAvoidsRoot outerLeaf
    · exact qRoot
    · exact outerAvoidsRoot outerZ
  · intro i
    fin_cases i
    · exact outerAvoidsNeighbors outerU
    · exact pNear
    · exact outerAvoidsNeighbors outerLeaf
    · exact qNear
    · exact outerAvoidsNeighbors outerZ

private theorem outer_vertex_has_at_most_three_exterior_neighbors
    (regular : ∀ v, G.degree v = 4) {root x : V} (leaf : x ∈ secondLayer G root) :
    (G.neighborFinset x ∩ outsideRadiusTwo G root).card ≤ 3 := by
  obtain ⟨a, near, arm⟩ := Finset.mem_biUnion.mp leaf
  have parent : a ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase arm)).symm
  have subset : G.neighborFinset x ∩ outsideRadiusTwo G root ⊆
      (G.neighborFinset x).erase a := by
    intro z h
    obtain ⟨xz, out⟩ := Finset.mem_inter.mp h
    have different : z ≠ a := fun eq => ((mem_outsideRadiusTwo_iff G).mp out).2.1
      (eq.symm ▸ (G.mem_neighborFinset _ _).mp near)
    exact Finset.mem_erase.mpr ⟨different, xz⟩
  calc
    _ ≤ ((G.neighborFinset x).erase a).card := Finset.card_le_card subset
    _ = 3 := by rw [Finset.card_erase_of_mem parent, G.card_neighborFinset_eq_degree, regular]

/-- An exterior vertex that sees at least three leaves excludes every other exterior neighbor of
any of those leaves from seeing even two leaves. Counting exterior incidences then forces at
least eleven vertices outside each radius-two ball. -/
theorem four_regular_no_eight_order_at_least_twenty_eight [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 28 ≤ Fintype.card V := by
  classical
  obtain ⟨root⟩ := ‹Nonempty V›
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let rate (y : V) := (outerNeighbors G root y).card
  let high := outside.filter (fun y => 3 ≤ rate y)
  let two := outside.filter (fun y => rate y = 2)
  let one := outside.filter (fun y => rate y = 1)
  let marked := outer.filter (fun x => ∃ y ∈ high, G.Adj x y)
  have outerCard : outer.card = 12 := card_secondLayer G regular noSquare root
  have sharedForbidden {x p q : V} (hx : x ∈ outer) (hp : p ∈ high) (hq : q ∈ outside)
      (rateQ : 2 ≤ rate q) (xp : G.Adj x p) (xq : G.Adj x q) : p = q := by
    by_contra different
    obtain ⟨outsideP, rateP⟩ := Finset.mem_filter.mp hp
    exact noEight (eight_cycle_of_shared_exterior_neighbor G noSquare noTriangle
      outsideP hq different (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xp.symm, hx⟩)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xq.symm, hx⟩) rateP rateQ)
  have highAt (x : V) (hx : x ∈ outer) :
      (G.neighborFinset x ∩ high).card = if ∃ y ∈ high, G.Adj x y then 1 else 0 := by
    split_ifs with markedX
    · obtain ⟨p, hp, xp⟩ := markedX
      apply le_antisymm
      · apply Finset.card_le_one.mpr
        intro u hu v hv
        obtain ⟨xu, highU⟩ := Finset.mem_inter.mp hu
        obtain ⟨xv, highV⟩ := Finset.mem_inter.mp hv
        obtain ⟨outV, rateV⟩ := Finset.mem_filter.mp highV
        exact sharedForbidden hx highU outV (by omega)
          ((G.mem_neighborFinset _ _).mp xu) ((G.mem_neighborFinset _ _).mp xv)
      · exact Nat.succ_le_of_lt (Finset.card_pos.mpr
          ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xp, hp⟩⟩)
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p h
      exact markedX ⟨p, (Finset.mem_inter.mp h).2, (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1⟩
  have highIncidence : (∑ y ∈ high, rate y) = marked.card := by
    calc
      _ = (edgesBetween G high outer).card := (card_edgesBetween G high outer).symm
      _ = ∑ x ∈ outer, (G.neighborFinset x ∩ high).card := by
        rw [swap_card_edgesBetween G high outer, card_edgesBetween]
      _ = ∑ _x ∈ marked, 1 := by
        simp only [marked, Finset.sum_filter]
        exact Finset.sum_congr rfl highAt
      _ = _ := by simp
  have markedSubset : marked ⊆ outer := Finset.filter_subset _ _
  have markedBound : marked.card ≤ 12 := outerCard ▸ Finset.card_le_card markedSubset
  have rateUpper (y : V) : rate y ≤ 4 := by
    calc
      _ ≤ (G.neighborFinset y).card := Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [G.card_neighborFinset_eq_degree, regular]
  have highUpper : marked.card ≤ 4 * high.card := by
    rw [← highIncidence]
    calc
      _ ≤ ∑ _y ∈ high, 4 := Finset.sum_le_sum (fun y _ => rateUpper y)
      _ = _ := by simp [Nat.mul_comm]
  have noTwoAt {x : V} (hx : x∈marked) : (G.neighborFinset x ∩ two).card = 0 := by
    obtain ⟨leaf, p, hp, xp⟩ := Finset.mem_filter.mp hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨xq, twoQ⟩ := Finset.mem_inter.mp hq
    obtain ⟨outQ, rateQ⟩ := Finset.mem_filter.mp twoQ
    have same := sharedForbidden leaf hp outQ (le_of_eq rateQ.symm)
      xp ((G.mem_neighborFinset _ _).mp xq)
    subst q
    have many := (Finset.mem_filter.mp hp).2
    omega
  have twoIncidence : (∑ y ∈ two, rate y) = 2 * two.card := by
    rw [Finset.sum_const_nat (s := two) (m := 2) (fun y h => (Finset.mem_filter.mp h).2)]
    exact Nat.mul_comm _ _
  let unmarked := outer \ marked
  have countUnmarked : unmarked.card + marked.card = 12 := by
    simpa only [outerCard] using Finset.card_sdiff_add_card_eq_card markedSubset
  have mediumEdges : 2 * two.card ≤ 3 * unmarked.card := by
    calc
      2 * two.card = (edgesBetween G two outer).card :=
        twoIncidence.symm.trans (card_edgesBetween G two outer).symm
      _ = ∑ x ∈ outer, (G.neighborFinset x ∩ two).card := by
        rw [swap_card_edgesBetween G two outer, card_edgesBetween]
      _ = ∑ x ∈ unmarked, (G.neighborFinset x ∩ two).card := by
        symm
        apply Finset.sum_subset Finset.sdiff_subset
        intro x hx notUnmarked
        have inMarked : x ∈ marked := by
          by_contra notMarked
          exact notUnmarked (Finset.mem_sdiff.mpr ⟨hx, notMarked⟩)
        exact noTwoAt inMarked
      _ ≤ ∑ _x ∈ unmarked, 3 := by
        apply Finset.sum_le_sum
        intro x hx
        have leaf : x ∈ outer := (Finset.mem_sdiff.mp hx).1
        have subset : G.neighborFinset x ∩ two ⊆ G.neighborFinset x ∩ outside := by
          intro z hz
          obtain ⟨near, inTwo⟩ := Finset.mem_inter.mp hz
          exact Finset.mem_inter.mpr ⟨near, (Finset.mem_filter.mp inTwo).1⟩
        exact (Finset.card_le_card subset).trans
          (outer_vertex_has_at_most_three_exterior_neighbors G regular leaf)
      _ = _ := by simp [Nat.mul_comm]
  have mediumCapacity : 2 * two.card + 3 * marked.card ≤ 36 := by omega
  have population : high.card + two.card + one.card ≤ outside.card := by
    rw [Finset.card_eq_sum_ones high, Finset.card_eq_sum_ones two, Finset.card_eq_sum_ones one,
      Finset.card_eq_sum_ones outside]
    simp only [high, two, one, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> omega
  have totalEdges :
      (∑ y ∈ outside, rate y) = marked.card + 2 * two.card + one.card := by
    calc
      _ = ∑ y ∈ outside, ((if 3 ≤ rate y then rate y else 0) +
          (if rate y = 2 then 2 else 0) + (if rate y = 1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> omega
      _ = (∑ y ∈ high, rate y) + (∑ _y ∈ two, 2) + (∑ _y ∈ one, 1) := by
        simp only [high, two, one, Finset.sum_add_distrib, Finset.sum_filter]
      _ = _ := by simp [highIncidence, Nat.mul_comm]
  have demand := external_edges_lower_bound G regular noSquare noTriangle noEight root
  change 24 ≤ (edgesBetween G outer outside).card at demand
  rw [swap_card_edgesBetween G outer outside, card_edgesBetween] at demand
  change 24 ≤ ∑ y ∈ outside, rate y at demand
  rw [totalEdges] at demand
  have outsideLarge : 11 ≤ outside.card := by omega
  have order := outside_card_add_seventeen G regular noSquare noTriangle root
  change outside.card + 17 = Fintype.card V at order
  omega

theorem eight_cycle_for_order_le_twenty_seven [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 27) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_twenty_eight G regular noSquare noTriangle absent
  omega

end Erdos64
