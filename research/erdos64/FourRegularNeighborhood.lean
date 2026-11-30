import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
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


private theorem branch_vertex_ne_of_near
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root a b u v : V} (ha : G.Adj root a) (hb : G.Adj root b) (hab : a ≠ b)
    (hu : u ∈ branch G root a) (hv : v ∈ branch G root b) : u ≠ v := by
  have disjoint := distinct_branches_disjoint G noSquare root
    ((G.mem_neighborFinset _ _).mpr ha) ((G.mem_neighborFinset _ _).mpr hb) hab
  intro eq
  exact Finset.disjoint_left.mp disjoint hu (eq.symm ▸ hv)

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
      (hz : z ∈ branch G root p) (hw : w ∈ branch G root q) : z ≠ w :=
    branch_vertex_ne_of_near G noSquare hp hq hpq hz hw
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

private def SaturatedMatching (root a : V) : Prop :=
  ∃ b ∈ (G.neighborFinset root).erase a,
    (∀ e ∈ edgesBetween G (branch G root a) (secondLayer G root), e.2 ∈ branch G root b) ∧
    (∀ u ∈ branch G root a, ∃ v ∈ branch G root b, G.Adj u v)

private def SaturatedStar (root a : V) : Prop :=
  ∃ u ∈ branch G root a,
    (∀ e ∈ edgesBetween G (branch G root a) (secondLayer G root), e.1 = u) ∧
    (∀ b ∈ (G.neighborFinset root).erase a, ∃ v ∈ branch G root b, G.Adj u v)

private theorem branch_to_outer_edges_bound_and_shape
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root a : V} (ha : G.Adj root a) :
    (edgesBetween G (branch G root a) (secondLayer G root)).card ≤ 3 ∧
      ((edgesBetween G (branch G root a) (secondLayer G root)).card = 3 →
        SaturatedMatching G root a ∨ SaturatedStar G root a) := by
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
  by_cases shared : ∀ e f : ↥edges, parent e = parent f
  · let toSource (e : ↥edges) : ↥sources := ⟨e.1.1, (fromEdge e).1⟩
    have injective : Function.Injective toSource :=
      fun e f eq => equalEdges e f (congrArg Subtype.val eq) (shared e f)
    refine ⟨?_, fun saturated => Or.inl ?_⟩
    · simpa [sourcesCard] using Fintype.card_le_of_injective toSource injective
    · change edges.card = 3 at saturated
      obtain ⟨first, firstMem⟩ := Finset.card_pos.mp (show 0 < edges.card by omega)
      let e : ↥edges := ⟨first, firstMem⟩
      have cards : Fintype.card ↥edges = Fintype.card ↥sources := by simp [saturated, sourcesCard]
      have surjective := ((Fintype.bijective_iff_injective_and_card toSource).mpr ⟨injective, cards⟩).2
      refine ⟨parent e, (parentData e).1, ?_, ?_⟩
      · intro f hf
        exact shared ⟨f, hf⟩ e ▸ (parentData ⟨f, hf⟩).2
      · intro x hx
        obtain ⟨f, eq⟩ := surjective ⟨x, hx⟩
        have equal : f.1.1 = x := congrArg Subtype.val eq
        exact ⟨f.1.2, shared f e ▸ (parentData f).2, equal ▸ (fromEdge f).2.2⟩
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
    refine ⟨?_, fun saturated => Or.inr ?_⟩
    · simpa [parentsCard] using Fintype.card_le_of_injective toParent injective
    · change edges.card = 3 at saturated
      have cards : Fintype.card ↥edges = Fintype.card ↥otherParents := by simp [saturated, parentsCard]
      have surjective := ((Fintype.bijective_iff_injective_and_card toParent).mpr ⟨injective, cards⟩).2
      refine ⟨e.1.1, (fromEdge e).1, fun g hg => allUse ⟨g,hg⟩, ?_⟩
      intro b hb
      obtain ⟨g, eq⟩ := surjective ⟨b, hb⟩
      have equal : parent g = b := congrArg Subtype.val eq
      exact ⟨g.1.2, equal ▸ (parentData g).2, allUse g ▸ (fromEdge g).2.2⟩

/-- Without an eight-cycle, at most three edges from any one branch remain in the second layer. -/
theorem branch_to_outer_edges_le_three
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root a : V} (ha : G.Adj root a) :
    (edgesBetween G (branch G root a) (secondLayer G root)).card ≤ 3 :=
  (branch_to_outer_edges_bound_and_shape G regular noSquare noTriangle noEight ha).1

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

/-- When the second-layer edge bound is attained, every second-layer vertex has an
adjacent vertex in that layer. -/
private theorem outer_has_neighbor_at_capacity
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (saturated : (edgesBetween G (secondLayer G root) (secondLayer G root)).card = 12)
    {x : V} (hx : x ∈ secondLayer G root) : ∃ y ∈ secondLayer G root, G.Adj x y := by
  classical
  let parents := G.neighborFinset root
  let outer := secondLayer G root
  let edges (a : V) := edgesBetween G (branch G root a) outer
  have near {a : V} (ha : a ∈ parents) : G.Adj root a := (G.mem_neighborFinset _ _).mp ha
  have leaf {a u : V} (ha : a ∈ parents) (hu : u ∈ branch G root a) : u ∈ outer :=
    Finset.mem_biUnion.mpr ⟨a, ha, hu⟩
  have toEdge {a u v : V} (hu : u ∈ branch G root a) (hv : v ∈ outer)
      (adj : G.Adj u v) : (u,v) ∈ edges a :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩, adj⟩
  have eachLe (a : V) (ha : a ∈ parents) : (edges a).card ≤ 3 :=
    branch_to_outer_edges_le_three G regular noSquare noTriangle noEight (near ha)
  have sumSaturated : (∑ a ∈ parents, (edges a).card) = (∑ _a ∈ parents, 3) := by
    calc
      _ = (edgesBetween G outer outer).card := by
        simp only [edges, card_edgesBetween]
        exact (Finset.sum_biUnion (distinct_branches_disjoint G noSquare root)).symm
      _ = 12 := saturated
      _ = _ := by simp [parents, G.card_neighborFinset_eq_degree, regular]
  have eachSaturated (a : V) (ha : a ∈ parents) : (edges a).card = 3 := by
    by_contra unequal
    have below := lt_of_le_of_ne (eachLe a ha) unequal
    have strict := Finset.sum_lt_sum eachLe ⟨a, ha, below⟩
    exact (ne_of_lt strict) sumSaturated
  have shape {a : V} (ha : a ∈ parents) : SaturatedMatching G root a ∨ SaturatedStar G root a :=
    (branch_to_outer_edges_bound_and_shape G regular noSquare noTriangle noEight (near ha)).2
      (eachSaturated a ha)
  have adjacentBranchIsStar {a b u v : V} (ha : a ∈ parents) (hb : b ∈ parents)
      (hu : u ∈ branch G root a) (hv : v ∈ branch G root b) (uv : G.Adj u v)
      (allFromU : ∀ e ∈ edges a, e.1 = u) : SaturatedStar G root b := by
    rcases shape hb with matched | star
    · obtain ⟨d, dParent, toD, cover⟩ := matched
      have uInD : u ∈ branch G root d := toD (v,u) (toEdge hv (leaf ha hu) uv.symm)
      have ad : a = d := by
        by_contra different
        exact (branch_vertex_ne_of_near G noSquare (near ha) (near (Finset.mem_of_mem_erase dParent))
          different hu uInD) rfl
      subst d
      have room : ({v} : Finset V).card < (branch G root b).card := by
        simp [card_branch G regular (near hb)]
      obtain ⟨v', hv', notV⟩ := Finset.exists_mem_notMem_of_card_lt_card room
      have v'NotV : v' ≠ v := by simpa using notV
      obtain ⟨w, hw, adj⟩ := cover v' hv'
      have wu : w = u := allFromU (w,v') (toEdge hw (leaf hb hv') adj.symm)
      have uv' : G.Adj u v' := wu ▸ adj.symm
      have uNotB : u ≠ b := by
        intro eq
        exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
          hb (eq ▸ leaf ha hu)
      exact (v'NotV (neighbor_in_branch_unique G noSquare uNotB hv' hv uv' uv)).elim
    · exact star
  have noStar {a : V} (ha : a ∈ parents) : ¬ SaturatedStar G root a := by
    intro star
    obtain ⟨u, hu, allFromU, reachU⟩ := star
    have rest : (parents.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem ha]
      simp [parents, G.card_neighborFinset_eq_degree, regular]
    have many : 1 < (parents.erase a).card := by omega
    obtain ⟨b, c, inB, inC, bNotC⟩ := Finset.one_lt_card_iff.mp many
    have hb : b ∈ parents := Finset.mem_of_mem_erase inB
    have hc : c ∈ parents := Finset.mem_of_mem_erase inC
    obtain ⟨v, hv, uv⟩ := reachU b inB
    obtain ⟨w, hw, uw⟩ := reachU c inC
    obtain ⟨v0, _, fromV, reachV⟩ := adjacentBranchIsStar ha hb hu hv uv allFromU
    obtain ⟨w0, _, fromW, _⟩ := adjacentBranchIsStar ha hc hu hw uw allFromU
    have vCenter : v = v0 := fromV (v,u) (toEdge hv (leaf ha hu) uv.symm)
    have wCenter : w = w0 := fromW (w,u) (toEdge hw (leaf ha hu) uw.symm)
    subst v0
    subst w0
    obtain ⟨w', hw', vw'⟩ := reachV c (Finset.mem_erase.mpr ⟨bNotC.symm, hc⟩)
    have equal : w' = w := fromW (w',v) (toEdge hw' (leaf hb hv) vw'.symm)
    exact noTriangle u v w uv (equal ▸ vw') uw.symm
  obtain ⟨a, ha, arm⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, _, cover⟩ := (shape ha).resolve_right (noStar ha)
  obtain ⟨y, hy, adj⟩ := cover x arm
  exact ⟨y, leaf (Finset.mem_of_mem_erase hb) hy, adj⟩

private theorem outer_vertex_has_at_most_two_exterior_neighbors
    (regular : ∀ v, G.degree v = 4)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root x y : V} (hx : x ∈ secondLayer G root) (hy : y ∈ secondLayer G root)
    (xy : G.Adj x y) :
    (G.neighborFinset x ∩ outsideRadiusTwo G root).card ≤ 2 := by
  obtain ⟨a, near, arm⟩ := Finset.mem_biUnion.mp hx
  have aNeighbor : a ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase arm)).symm
  have diff : y ≠ a := by
    intro eq
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root) near (eq ▸ hy)
  have yIn : y ∈ (G.neighborFinset x).erase a :=
    Finset.mem_erase.mpr ⟨diff, (G.mem_neighborFinset _ _).mpr xy⟩
  have included : G.neighborFinset x ∩ outsideRadiusTwo G root ⊆
      ((G.neighborFinset x).erase a).erase y := by
    intro z hz
    obtain ⟨xz, out⟩ := Finset.mem_inter.mp hz
    obtain ⟨_, notNear, notOuter⟩ := (mem_outsideRadiusTwo_iff G).mp out
    have za : z ≠ a := fun eq => notNear (eq.symm ▸ (G.mem_neighborFinset _ _).mp near)
    have zy : z ≠ y := fun eq => notOuter (eq.symm ▸ hy)
    exact Finset.mem_erase.mpr ⟨zy, Finset.mem_erase.mpr ⟨za, xz⟩⟩
  calc
    _ ≤ (((G.neighborFinset x).erase a).erase y).card := Finset.card_le_card included
    _ = 2 := by rw [Finset.card_erase_of_mem yIn, Finset.card_erase_of_mem aNeighbor,
      G.card_neighborFinset_eq_degree, regular]

private theorem outer_degree_count_exact
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) (root : V) :
    48 = 12 + (edgesBetween G (secondLayer G root) (secondLayer G root)).card +
      (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card := by
  let near := G.neighborFinset root
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  have layersDisjoint : Disjoint near outer := first_and_second_layers_disjoint G noTriangle root
  have outerCard : outer.card = 12 := card_secondLayer G regular noSquare root
  have nearDegree (x : V) (hx : x ∈ outer) : (G.neighborFinset x ∩ near).card = 1 := by
    apply le_antisymm
    · apply Finset.card_le_one.mpr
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
    · obtain ⟨a, nearA, armA⟩ := Finset.mem_biUnion.mp hx
      have ax := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase armA)
      exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax.symm, nearA⟩⟩
  have outsideNear : Disjoint near outside := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((mem_outsideRadiusTwo_iff G).mp hy).2.1 ((G.mem_neighborFinset _ _).mp hx)
  have outsideOuter : Disjoint outer outside := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ((mem_outsideRadiusTwo_iff G).mp hy).2.2 hx
  have degrees (x : V) (hx : x ∈ outer) :
      4 = 1 + (G.neighborFinset x ∩ outer).card + (G.neighborFinset x ∩ outside).card := by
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
    have exactCover : G.neighborFinset x =
        ((G.neighborFinset x ∩ near) ∪ (G.neighborFinset x ∩ outer)) ∪
          (G.neighborFinset x ∩ outside) :=
      Finset.Subset.antisymm cover (Finset.union_subset
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left)
    have noOverlap : Disjoint ((G.neighborFinset x ∩ near) ∪ (G.neighborFinset x ∩ outer))
        (G.neighborFinset x ∩ outside) := Finset.disjoint_union_left.mpr
      ⟨outsideNear.mono Finset.inter_subset_right Finset.inter_subset_right,
        outsideOuter.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have split := congrArg Finset.card exactCover
    rw [G.card_neighborFinset_eq_degree, regular, Finset.card_union_of_disjoint noOverlap,
      Finset.card_union_of_disjoint (layersDisjoint.mono Finset.inter_subset_right Finset.inter_subset_right),
      nearDegree x hx] at split
    exact split
  change 48 = 12 + (edgesBetween G outer outer).card + (edgesBetween G outer outside).card
  rw [card_edgesBetween, card_edgesBetween]
  calc
    _ = ∑ _x ∈ outer, 4 := by simp [outerCard]
    _ = ∑ x ∈ outer, (1 + (G.neighborFinset x ∩ outer).card +
        (G.neighborFinset x ∩ outside).card) := Finset.sum_congr rfl degrees
    _ = _ := by simp [Finset.sum_add_distrib, outerCard]

private theorem outer_degree_count
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) (root : V) :
    48 ≤ 12 + (edgesBetween G (secondLayer G root) (secondLayer G root)).card +
      (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card :=
  (outer_degree_count_exact G regular noSquare noTriangle root).le

private theorem external_edges_lower_bound
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G)
    (root : V) :
    24 ≤ (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card := by
  have demand := outer_degree_count G regular noSquare noTriangle root
  have internal := outer_edges_card_le_twelve G regular noSquare noTriangle noEight root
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

private theorem eight_cycle_of_exterior_path
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root p q u leaf z a c : V}
    (outsideP : p ∈ outsideRadiusTwo G root) (outsideQ : q ∈ outsideRadiusTwo G root) (different : p ≠ q)
    (inP : u ∈ outerNeighbors G root p) (atP : leaf ∈ outerNeighbors G root p)
    (atQ : leaf ∈ outerNeighbors G root q) (inQ : z ∈ outerNeighbors G root q)
    (uNotLeaf : u ≠ leaf) (zNotLeaf : z ≠ leaf)
    (nearA : G.Adj root a) (nearC : G.Adj root c) (parentsDistinct : a ≠ c)
    (inA : u ∈ branch G root a) (inC : z ∈ branch G root c) : cycleGraph 8 ⊑ G := by
  have outerU := (Finset.mem_inter.mp inP).2
  have outerZ := (Finset.mem_inter.mp inQ).2
  have uNotZ := branch_vertex_ne_of_near G noSquare nearA nearC parentsDistinct inA inC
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
  have outerU := (Finset.mem_inter.mp inP).2
  obtain ⟨a, aNear, inA⟩ := Finset.mem_biUnion.mp outerU
  have nearA := (G.mem_neighborFinset _ _).mp aNear
  have parentsDistinct : a ≠ c := fun eq => notC (eq ▸ inA)
  exact eight_cycle_of_exterior_path G noSquare noTriangle outsideP outsideQ different
    inP atP atQ inQ uNotLeaf zNotLeaf nearA nearC parentsDistinct inA inC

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

private theorem eight_cycle_of_parallel_exterior_pairs
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b u u' v v' p q : V} (ha : G.Adj root a) (hb : G.Adj root b) (hab : a ≠ b)
    (hu : u ∈ branch G root a) (hu' : u' ∈ branch G root a)
    (hv : v ∈ branch G root b) (hv' : v' ∈ branch G root b)
    (uDistinct : u ≠ u') (vDistinct : v ≠ v')
    (outsideP : p ∈ outsideRadiusTwo G root) (outsideQ : q ∈ outsideRadiusTwo G root)
    (pqDistinct : p ≠ q)
    (pu : G.Adj p u) (pv' : G.Adj p v') (qv : G.Adj q v) (qu' : G.Adj q u') : cycleGraph 8 ⊑ G := by
  have outer {parent x : V} (near : G.Adj root parent) (arm : x ∈ branch G root parent) :
      x ∈ secondLayer G root := Finset.mem_biUnion.mpr ⟨parent, (G.mem_neighborFinset _ _).mpr near, arm⟩
  have nearOff {x : V} (hx : x ∈ secondLayer G root) :
      a ≠ x ∧ b ≠ x := by
    have disjoint := first_and_second_layers_disjoint G noTriangle root
    exact ⟨fun eq => Finset.disjoint_left.mp disjoint ((G.mem_neighborFinset _ _).mpr ha) (eq.symm ▸ hx),
      fun eq => Finset.disjoint_left.mp disjoint ((G.mem_neighborFinset _ _).mpr hb) (eq.symm ▸ hx)⟩
  have outOff {x : V} (hx : x ∈ outsideRadiusTwo G root) :
      x ≠ a ∧ x ≠ b ∧ x ≠ u ∧ x ≠ u' ∧ x ≠ v ∧ x ≠ v' := by
    obtain ⟨_, notNear, notOuter⟩ := (mem_outsideRadiusTwo_iff G).mp hx
    exact ⟨fun eq => notNear (eq.symm ▸ ha), fun eq => notNear (eq.symm ▸ hb),
      fun eq => notOuter (eq.symm ▸ outer ha hu), fun eq => notOuter (eq.symm ▸ outer ha hu'),
      fun eq => notOuter (eq.symm ▸ outer hb hv), fun eq => notOuter (eq.symm ▸ outer hb hv')⟩
  have nearU := nearOff (outer ha hu)
  have nearU' := nearOff (outer ha hu')
  have nearV := nearOff (outer hb hv)
  have nearV' := nearOff (outer hb hv')
  have offP := outOff outsideP
  have offQ := outOff outsideQ
  have leafNe : u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' :=
    ⟨branch_vertex_ne_of_near G noSquare ha hb hab hu hv,
      branch_vertex_ne_of_near G noSquare ha hb hab hu hv',
      branch_vertex_ne_of_near G noSquare ha hb hab hu' hv,
      branch_vertex_ne_of_near G noSquare ha hb hab hu' hv'⟩
  let label : Fin 8 → V := ![a, u, p, v', b, v, q, u']
  apply eight_cycle_of_labels G label
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp [label] at eq ⊢ <;> grind only
  · intro i
    have arm {parent x : V} (h : x ∈ branch G root parent) : G.Adj parent x :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase h)
    fin_cases i
    · exact arm hu
    · exact pu.symm
    · exact pv'
    · exact (arm hv').symm
    · exact arm hv
    · exact qv.symm
    · exact qu'
    · exact (arm hu').symm

/-- Exterior vertices incident to exactly two second-layer vertices. -/
def mediumExterior (root : V) : Finset V :=
  (outsideRadiusTwo G root).filter (fun w => (outerNeighbors G root w).card = 2)

private theorem mem_outerNeighbors_iff {root p x : V} :
    x ∈ outerNeighbors G root p ↔ G.Adj p x ∧ x ∈ secondLayer G root := by
  simp [outerNeighbors, G.mem_neighborFinset]

private theorem outside_ne_branch_parent {root p a : V}
    (hp : p ∈ outsideRadiusTwo G root) (ha : G.Adj root a) : p ≠ a :=
  fun eq => ((mem_outsideRadiusTwo_iff G).mp hp).2.1 (eq.symm ▸ ha)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem different_exterior_vertices_do_not_share_two_leaves
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {u v p q : V} (different : u ≠ v)
    (pu : G.Adj p u) (pv : G.Adj p v) (qu : G.Adj q u) (qv : G.Adj q v) : p = q :=
  (noSquare u p v q pu.symm pv qv.symm qu).resolve_left different


/-- Each exterior vertex with two leaves has a leaf belonging to no other such vertex. -/
private theorem medium_exterior_has_unshared_leaf
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p : V} (hp : p ∈ mediumExterior G root) :
    ∃ u v, u ∈ outerNeighbors G root p ∧ v ∈ outerNeighbors G root p ∧ u ≠ v ∧
      (G.neighborFinset u ∩ mediumExterior G root).card = 1 := by
  let two := mediumExterior G root
  let incidence (x : V) := G.neighborFinset x ∩ two
  obtain ⟨outsideP, cardP⟩ := Finset.mem_filter.mp hp
  obtain ⟨u, v, uNotV, pair⟩ := Finset.card_eq_two.mp cardP
  have uAtP : u ∈ outerNeighbors G root p := by simp [pair]
  have vAtP : v ∈ outerNeighbors G root p := by simp [pair]
  by_cases aloneU : (incidence u).card = 1
  · exact ⟨u, v, uAtP, vAtP, uNotV, aloneU⟩
  by_cases aloneV : (incidence v).card = 1
  · exact ⟨v, u, vAtP, uAtP, uNotV.symm, aloneV⟩
  have moreAt {x : V} (atP : x ∈ outerNeighbors G root p) (notOne : (incidence x).card ≠ 1) :
      ({p} : Finset V).card < (incidence x).card := by
    have px := ((mem_outerNeighbors_iff G).mp atP).1
    have positive : 0 < (incidence x).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr px.symm, hp⟩⟩
    simp only [Finset.card_singleton]
    omega
  obtain ⟨left, leftIncident, leftDifferent⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (moreAt uAtP aloneU)
  obtain ⟨right, rightIncident, rightDifferent⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (moreAt vAtP aloneV)
  have leftNotP : left ≠ p := by simpa using leftDifferent
  have rightNotP : right ≠ p := by simpa using rightDifferent
  obtain ⟨uLeft, leftMedium⟩ := Finset.mem_inter.mp leftIncident
  obtain ⟨vRight, rightMedium⟩ := Finset.mem_inter.mp rightIncident
  obtain ⟨outsideLeft, _⟩ := Finset.mem_filter.mp leftMedium
  obtain ⟨outsideRight, _⟩ := Finset.mem_filter.mp rightMedium
  obtain ⟨pu, outerU⟩ := (mem_outerNeighbors_iff G).mp uAtP
  obtain ⟨pv, outerV⟩ := (mem_outerNeighbors_iff G).mp vAtP
  have leftU := ((G.mem_neighborFinset _ _).mp uLeft).symm
  have rightV := ((G.mem_neighborFinset _ _).mp vRight).symm
  have uAtLeft : u ∈ outerNeighbors G root left :=
    (mem_outerNeighbors_iff G).mpr ⟨leftU, outerU⟩
  have vAtRight : v ∈ outerNeighbors G root right :=
    (mem_outerNeighbors_iff G).mpr ⟨rightV, outerV⟩
  have other {w : V} (hw : w ∈ two) (x : V) :
      ∃ y ∈ outerNeighbors G root w, y ≠ x := by
    have size : (outerNeighbors G root w).card = 2 := (Finset.mem_filter.mp hw).2
    obtain ⟨y, hy, different⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < (outerNeighbors G root w).card by simp [size])
    exact ⟨y, hy, by simpa using different⟩
  obtain ⟨v', atLeft, v'NotU⟩ := other leftMedium u
  obtain ⟨u', atRight, u'NotV⟩ := other rightMedium v
  obtain ⟨leftV', outerV'⟩ := (mem_outerNeighbors_iff G).mp atLeft
  obtain ⟨rightU', outerU'⟩ := (mem_outerNeighbors_iff G).mp atRight
  have v'NotV : v' ≠ v := by
    intro eq
    subst v'
    exact leftNotP (different_exterior_vertices_do_not_share_two_leaves G noSquare uNotV leftU leftV' pu pv)
  have u'NotU : u' ≠ u := by
    intro eq
    subst u'
    exact rightNotP (different_exterior_vertices_do_not_share_two_leaves G noSquare uNotV rightU' rightV pu pv)
  have leftNotRight : left ≠ right := by
    intro eq
    exact leftNotP (different_exterior_vertices_do_not_share_two_leaves G noSquare uNotV
      leftU (eq.symm ▸ rightV) pu pv)
  obtain ⟨a, aNear, armU⟩ := Finset.mem_biUnion.mp outerU
  obtain ⟨b, bNear, armV⟩ := Finset.mem_biUnion.mp outerV
  have ha := (G.mem_neighborFinset _ _).mp aNear
  have hb := (G.mem_neighborFinset _ _).mp bNear
  have ab : a ≠ b := by
    intro eq
    subst b
    exact uNotV (neighbor_in_branch_unique G noSquare
      (outside_ne_branch_parent G outsideP ha) armU armV pu pv)
  have armV' : v' ∈ branch G root b := by
    obtain ⟨c, cNear, arm⟩ := Finset.mem_biUnion.mp outerV'
    by_cases eq : c = b
    · exact eq ▸ arm
    · exact (noEight (eight_cycle_of_exterior_path G noSquare noTriangle outsideLeft outsideP leftNotP
        atLeft uAtLeft uAtP vAtP v'NotU uNotV.symm ((G.mem_neighborFinset _ _).mp cNear) hb eq arm armV)).elim
  have armU' : u' ∈ branch G root a := by
    obtain ⟨c, cNear, arm⟩ := Finset.mem_biUnion.mp outerU'
    by_cases eq : c = a
    · exact eq ▸ arm
    · exact (noEight (eight_cycle_of_exterior_path G noSquare noTriangle outsideRight outsideP rightNotP
        atRight vAtRight vAtP uAtP u'NotV uNotV ((G.mem_neighborFinset _ _).mp cNear) ha eq arm armU)).elim
  exact (noEight (eight_cycle_of_parallel_exterior_pairs G noSquare noTriangle ha hb ab armU armU'
    armV armV' u'NotU.symm v'NotV.symm outsideLeft outsideRight leftNotRight
    leftU leftV' rightV rightU')).elim

/-- A partition of the leaves met by two-neighbor exterior vertices into unshared leaves
and the possible centers of their stars. -/
structure MediumExteriorPartition (root : V) (leaves : Finset V) where
  centers : Finset V
  chosen : ↥(mediumExterior G root) → V
  other : ↥(mediumExterior G root) → V
  centers_subset : centers ⊆ leaves
  card_centers_add : centers.card + (mediumExterior G root).card = leaves.card
  chosen_injective : Function.Injective chosen
  incidences : ∀ p, chosen p ∈ outerNeighbors G root p.1 ∧ other p ∈ outerNeighbors G root p.1 ∧
    other p ∈ centers ∧ chosen p ∉ centers
  fiber_le_exterior_degree : ∀ v, ((mediumExterior G root).attach.filter (fun p => other p = v)).card ≤
    (G.neighborFinset v ∩ outsideRadiusTwo G root).card

private theorem medium_exterior_partition
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V} (leaves : Finset V)
    (covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ leaves) :
    Nonempty (MediumExteriorPartition G root leaves) := by
  classical
  let two := mediumExterior G root
  let witness (p : ↥two) := medium_exterior_has_unshared_leaf G noSquare noTriangle noEight p.2
  let chosen (p : ↥two) : V := Classical.choose (witness p)
  let other (p : ↥two) : V := Classical.choose (Classical.choose_spec (witness p))
  have endpoints (p : ↥two) : chosen p ∈ outerNeighbors G root p.1 ∧
      other p ∈ outerNeighbors G root p.1 ∧ chosen p ≠ other p ∧
      (G.neighborFinset (chosen p) ∩ two).card = 1 :=
    Classical.choose_spec (Classical.choose_spec (witness p))
  have atChosen (p : ↥two) : p.1 ∈ G.neighborFinset (chosen p) ∩ two :=
    Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((mem_outerNeighbors_iff G).mp (endpoints p).1).1.symm, p.2⟩
  have chosenInjective : Function.Injective chosen := by
    intro p q eq
    exact Subtype.ext (Finset.card_le_one.mp (le_of_eq (endpoints p).2.2.2)
      _ (atChosen p) _ (eq.symm ▸ atChosen q))
  let assigned := two.attach.image chosen
  have assignedSubset : assigned ⊆ leaves := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact covers _ p.2 (endpoints p).1
  have assignedCard : assigned.card = two.card := by
    change (two.attach.image chosen).card = _
    rw [Finset.card_image_of_injective _ chosenInjective, Finset.card_attach]
  have otherUnassigned (p : ↥two) : other p ∉ assigned := by
    intro hx
    obtain ⟨q, _, eq⟩ := Finset.mem_image.mp hx
    have pNear : G.Adj p.1 (chosen q) := eq.symm ▸ ((mem_outerNeighbors_iff G).mp (endpoints p).2.1).1
    have pAt : p.1 ∈ G.neighborFinset (chosen q) ∩ two :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr pNear.symm, p.2⟩
    have same : p = q := Subtype.ext (Finset.card_le_one.mp (le_of_eq (endpoints q).2.2.2)
      _ pAt _ (atChosen q))
    subst q
    exact (endpoints p).2.2.1 eq
  let available := leaves \ assigned
  have fiberUnder (v : V) : (two.attach.filter (fun p => other p = v)).card ≤
      (G.neighborFinset v ∩ outsideRadiusTwo G root).card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro p hp
      have eq := (Finset.mem_filter.mp hp).2
      have adjacent : G.Adj p.1 v := eq ▸ ((mem_outerNeighbors_iff G).mp (endpoints p).2.1).1
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adjacent.symm,
        (Finset.mem_filter.mp p.2).1⟩
    · intro p _ q _ eq
      exact Subtype.ext eq
  have balance : available.card + two.card = leaves.card := by
    rw [← assignedCard]
    exact Finset.card_sdiff_add_card_eq_card assignedSubset
  refine ⟨⟨available, chosen, other, Finset.sdiff_subset, balance, chosenInjective, ?_, fiberUnder⟩⟩
  intro p
  have chosenAssigned : chosen p ∈ assigned := Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩
  exact ⟨(endpoints p).1, (endpoints p).2.1,
    Finset.mem_sdiff.mpr ⟨covers _ p.2 (endpoints p).2.1, otherUnassigned p⟩,
    fun h => (Finset.mem_sdiff.mp h).2 chosenAssigned⟩

/-- Assign one unshared leaf to each two-neighbor exterior vertex. The other endpoints are
unchosen, so their exterior degree bounds the number of times each can serve. -/
private theorem medium_exterior_capacity_with_equality
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V} (leaves : Finset V)
    (capacity : ℕ) (degreeCap : ∀ v ∈ leaves, (G.neighborFinset v ∩ outsideRadiusTwo G root).card ≤ capacity)
    (covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ leaves) :
    (capacity + 1) * (mediumExterior G root).card ≤ capacity * leaves.card ∧
    ((capacity + 1) * (mediumExterior G root).card = capacity * leaves.card →
      ∃ (centers : Finset V) (chosen other : ↥(mediumExterior G root) → V),
        centers ⊆ leaves ∧ centers.card + (mediumExterior G root).card = leaves.card ∧
        Function.Injective chosen ∧
        (∀ p, chosen p ∈ outerNeighbors G root p.1 ∧ other p ∈ outerNeighbors G root p.1 ∧
          other p ∈ centers ∧ chosen p ∉ centers) ∧
        ∀ v ∈ centers, ((mediumExterior G root).attach.filter (fun p => other p = v)).card = capacity ∧
          (G.neighborFinset v ∩ outsideRadiusTwo G root).card = capacity) := by
  classical
  obtain ⟨star⟩ := medium_exterior_partition G noSquare noTriangle noEight leaves covers
  let two := mediumExterior G root
  let other := star.other
  let available := star.centers
  have maps : (two.attach : Set ↥two).MapsTo other available :=
    fun p _ => (star.incidences p).2.2.1
  have fiberBound (v : V) (hv : v ∈ available) :
      (two.attach.filter (fun p => other p = v)).card ≤ capacity :=
    (star.fiber_le_exterior_degree v).trans (degreeCap v (star.centers_subset hv))
  have partnerBound : two.card ≤ capacity * available.card := by
    calc
      two.card = two.attach.card := Finset.card_attach.symm
      _ = ∑ v ∈ available, (two.attach.filter (fun p => other p = v)).card :=
        Finset.card_eq_sum_card_fiberwise maps
      _ ≤ ∑ _v ∈ available, capacity := Finset.sum_le_sum fiberBound
      _ = _ := by simp [Nat.mul_comm]
  have count : two.card + available.card = leaves.card := (Nat.add_comm two.card available.card).trans star.card_centers_add
  have bound : (capacity + 1) * two.card ≤ capacity * leaves.card := by
    calc
      _ = capacity * two.card + two.card := by rw [Nat.add_mul, one_mul]
      _ ≤ capacity * two.card + capacity * available.card := Nat.add_le_add_left partnerBound _
      _ = capacity * leaves.card := by rw [← Nat.mul_add, count]
  refine ⟨bound, ?_⟩
  intro equal
  change (capacity + 1) * two.card = capacity * leaves.card at equal
  rw [Nat.add_mul, one_mul, ← count, Nat.mul_add] at equal
  have twice : two.card = capacity * available.card := Nat.add_left_cancel equal
  have sumExact : (∑ v ∈ available, (two.attach.filter (fun p => other p = v)).card) =
      ∑ _v ∈ available, capacity := by
    rw [← Finset.card_eq_sum_card_fiberwise maps, Finset.card_attach]
    simpa [Nat.mul_comm] using twice
  refine ⟨available, star.chosen, other, star.centers_subset, star.card_centers_add,
    star.chosen_injective, star.incidences, ?_⟩
  intro v hv
  have full : (two.attach.filter (fun p => other p = v)).card = capacity := by
    by_contra unequal
    exact (ne_of_lt (Finset.sum_lt_sum fiberBound ⟨v, hv, lt_of_le_of_ne (fiberBound v hv) unequal⟩)) sumExact
  exact ⟨full, le_antisymm (degreeCap v (star.centers_subset hv))
    (full ▸ star.fiber_le_exterior_degree v)⟩

private theorem medium_exterior_capacity
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V} (leaves : Finset V)
    (capacity : ℕ) (degreeCap : ∀ v ∈ leaves, (G.neighborFinset v ∩ outsideRadiusTwo G root).card ≤ capacity)
    (covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ leaves) :
    (capacity + 1) * (mediumExterior G root).card ≤ capacity * leaves.card :=
  (medium_exterior_capacity_with_equality G noSquare noTriangle noEight leaves capacity degreeCap covers).1

private def highExterior (root : V) : Finset V :=
  (outsideRadiusTwo G root).filter (fun y => 3 ≤ (outerNeighbors G root y).card)

noncomputable def branchesSeenBy (root p : V) : Finset V := by
  classical
  exact (G.neighborFinset root).filter (fun a => ∃ x ∈ branch G root a, x ∈ outerNeighbors G root p)

private theorem card_branches_seen_by_exterior
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root p : V} (outside : p ∈ outsideRadiusTwo G root) :
    (branchesSeenBy G root p).card = (outerNeighbors G root p).card := by
  classical
  let seen := branchesSeenBy G root p
  let witnesses (a : V) := outerNeighbors G root p ∩ branch G root a
  have covers : seen.biUnion witnesses = outerNeighbors G root p := by
    ext x
    constructor
    · intro h
      obtain ⟨_, _, present⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_inter.mp present).1
    · intro hx
      obtain ⟨a, ha, arm⟩ := Finset.mem_biUnion.mp ((mem_outerNeighbors_iff G).mp hx).2
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, x, arm, hx⟩, Finset.mem_inter.mpr ⟨hx, arm⟩⟩
  have disjoint : (↑seen : Set V).PairwiseDisjoint witnesses := by
    intro a ha b hb different
    exact (distinct_branches_disjoint G noSquare root (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 different).mono Finset.inter_subset_right Finset.inter_subset_right
  have each (a : V) (ha : a ∈ seen) : (witnesses a).card = 1 := by
    obtain ⟨near, x, hx, xp⟩ := Finset.mem_filter.mp ha
    have upper := outside_vertex_sees_at_most_one_in_branch G noSquare outside ((G.mem_neighborFinset _ _).mp near)
    have positive : 0 < (witnesses a).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨xp, hx⟩⟩
    exact le_antisymm upper positive
  change seen.card = (outerNeighbors G root p).card
  rw [← covers, Finset.card_biUnion disjoint]
  calc
    _ = ∑ _a ∈ seen, 1 := by simp
    _ = _ := (Finset.sum_congr rfl each).symm

private theorem common_branches_seen_by_exterior_at_most_one
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p q : V}
    (pOut : p ∈ outsideRadiusTwo G root) (qOut : q ∈ outsideRadiusTwo G root) (pq : p ≠ q)
    (high : 3 ≤ (outerNeighbors G root p).card) (medium : 2 ≤ (outerNeighbors G root q).card) :
    (branchesSeenBy G root p ∩ branchesSeenBy G root q).card ≤ 1 := by
  have separate {x y : V} (hp : x ∈ outerNeighbors G root p) (hq : y ∈ outerNeighbors G root q) : x ≠ y := by
    intro same
    subst y
    exact noEight (eight_cycle_of_shared_exterior_neighbor G noSquare noTriangle pOut qOut pq hp hq high medium)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra distinct
  obtain ⟨aP, aQ⟩ := Finset.mem_inter.mp ha
  obtain ⟨bP, bQ⟩ := Finset.mem_inter.mp hb
  obtain ⟨nearA, x, xA, xp⟩ := Finset.mem_filter.mp aP
  obtain ⟨_, x', x'A, x'q⟩ := Finset.mem_filter.mp aQ
  obtain ⟨nearB, y, yB, yp⟩ := Finset.mem_filter.mp bP
  obtain ⟨_, y', y'B, y'q⟩ := Finset.mem_filter.mp bQ
  have adj {v w : V} (h : w ∈ outerNeighbors G root v) : G.Adj v w :=
    ((mem_outerNeighbors_iff G).mp h).1
  exact noEight (eight_cycle_of_parallel_exterior_pairs G noSquare noTriangle
    ((G.mem_neighborFinset _ _).mp nearA) ((G.mem_neighborFinset _ _).mp nearB) distinct
    xA x'A y'B yB (separate xp x'q) (separate yp y'q).symm pOut qOut pq
    (adj xp) (adj yp) (adj y'q) (adj x'q))

/-- Distinct exterior vertices with at least three and at least two second-layer neighbors,
respectively, have at most five second-layer neighbors in total if there is no eight-cycle. -/
theorem exterior_rates_sum_le_five_of_high
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p q : V}
    (pOut : p ∈ outsideRadiusTwo G root) (qOut : q ∈ outsideRadiusTwo G root) (pq : p ≠ q)
    (high : 3 ≤ (outerNeighbors G root p).card) (medium : 2 ≤ (outerNeighbors G root q).card) :
    (outerNeighbors G root p).card + (outerNeighbors G root q).card ≤ 5 := by
  have parents : (G.neighborFinset root).card = 4 := by rw [G.card_neighborFinset_eq_degree, regular]
  have both : branchesSeenBy G root p ∪ branchesSeenBy G root q ⊆ G.neighborFinset root :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have combined := Finset.card_le_card both
  have common := common_branches_seen_by_exterior_at_most_one G noSquare noTriangle noEight pOut qOut pq high medium
  have split := Finset.card_union_add_card_inter (branchesSeenBy G root p) (branchesSeenBy G root q)
  rw [card_branches_seen_by_exterior G noSquare pOut, card_branches_seen_by_exterior G noSquare qOut] at split
  omega

private theorem high_exterior_card_le_one
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (root : V) : (highExterior G root).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨pOut, pRate⟩ := Finset.mem_filter.mp hp
  obtain ⟨qOut, qRate⟩ := Finset.mem_filter.mp hq
  by_contra different
  have bound := exterior_rates_sum_le_five_of_high G regular noSquare noTriangle noEight pOut qOut different
    pRate ((by decide : 2 ≤ 3).trans qRate)
  omega

private theorem medium_exterior_card_eq_zero_of_four
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p : V} (pOut : p ∈ outsideRadiusTwo G root)
    (pRate : (outerNeighbors G root p).card = 4) : (mediumExterior G root).card = 0 := by
  by_contra habited
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero habited)
  obtain ⟨qOut, qRate⟩ := Finset.mem_filter.mp hq
  have pHigh : 3 ≤ (outerNeighbors G root p).card := by omega
  have distinct : p ≠ q := fun eq => by rw [eq] at pRate; omega
  have bound := exterior_rates_sum_le_five_of_high G regular noSquare noTriangle noEight pOut qOut distinct
    pHigh (le_of_eq qRate.symm)
  omega

private def singleExterior (root : V) : Finset V :=
  (outsideRadiusTwo G root).filter (fun y => (outerNeighbors G root y).card = 1)

private noncomputable def markedOuter (root : V) : Finset V := by
  classical
  exact (secondLayer G root).filter (fun x => ∃ y ∈ highExterior G root, G.Adj x y)

private noncomputable def unmarkedOuter (root : V) : Finset V :=
  secondLayer G root \ markedOuter G root

private theorem card_unmarked_add_marked
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (root : V) : (unmarkedOuter G root).card + (markedOuter G root).card = 12 := by
  have markedSubset : markedOuter G root ⊆ secondLayer G root := by
    unfold markedOuter
    exact Finset.filter_subset _ _
  rw [unmarkedOuter, Finset.card_sdiff_add_card_eq_card markedSubset, card_secondLayer G regular noSquare]

private theorem outerNeighbors_card_le_four (regular : ∀ v, G.degree v = 4) (root y : V) :
    (outerNeighbors G root y).card ≤ 4 := by
  calc
    _ ≤ (G.neighborFinset y).card := Finset.card_le_card Finset.inter_subset_left
    _ = 4 := by rw [G.card_neighborFinset_eq_degree, regular]

private theorem exterior_counts
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (root : V) :
    (highExterior G root).card + (mediumExterior G root).card + (singleExterior G root).card ≤
      (outsideRadiusTwo G root).card ∧
    (∑ y ∈ highExterior G root, (outerNeighbors G root y).card) = (markedOuter G root).card ∧
    (∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ unmarkedOuter G root) ∧
    (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card =
      (markedOuter G root).card + 2 * (mediumExterior G root).card + (singleExterior G root).card := by
  classical
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let rate (y : V) := (outerNeighbors G root y).card
  let high := highExterior G root
  let two := mediumExterior G root
  let one := singleExterior G root
  let marked := markedOuter G root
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
        change 3 ≤ rate v at rateV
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
        simp only [marked, markedOuter, Finset.sum_filter]
        exact Finset.sum_congr rfl highAt
      _ = _ := by simp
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
  have covers : ∀ p ∈ two, outerNeighbors G root p ⊆ unmarkedOuter G root := by
    intro p hp x hx
    obtain ⟨px, leaf⟩ := (mem_outerNeighbors_iff G).mp hx
    refine Finset.mem_sdiff.mpr ⟨leaf, ?_⟩
    intro inMarked
    have present : p ∈ G.neighborFinset x ∩ two :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr px.symm, hp⟩
    exact Finset.notMem_empty p ((Finset.card_eq_zero.mp (noTwoAt inMarked)) ▸ present)
  have population : high.card + two.card + one.card ≤ outside.card := by
    rw [Finset.card_eq_sum_ones high, Finset.card_eq_sum_ones two, Finset.card_eq_sum_ones one,
      Finset.card_eq_sum_ones outside]
    simp only [high, highExterior, two, mediumExterior, one, singleExterior,
      Finset.sum_filter, ← Finset.sum_add_distrib]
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
        simp only [high, highExterior, two, mediumExterior, one, singleExterior, outside, rate,
          Finset.sum_add_distrib, Finset.sum_filter]
      _ = _ := by simp [highIncidence, Nat.mul_comm]
  change high.card + two.card + one.card ≤ outside.card ∧ _ ∧ _ ∧
    (edgesBetween G outer outside).card = marked.card + 2 * two.card + one.card
  refine ⟨population, highIncidence, covers, ?_⟩
  rw [swap_card_edgesBetween G outer outside, card_edgesBetween]
  exact totalEdges

private theorem high_exterior_four_of_saturation
    (regular : ∀ v, G.degree v = 4) {root : V}
    (highIncidence : (∑ y ∈ highExterior G root, (outerNeighbors G root y).card) = (markedOuter G root).card)
    (highExact : (markedOuter G root).card = 4 * (highExterior G root).card)
    {p : V} (hp : p ∈ highExterior G root) : (outerNeighbors G root p).card = 4 := by
  have limit (y : V) (_ : y ∈ highExterior G root) := outerNeighbors_card_le_four G regular root y
  by_contra unequal
  have below := lt_of_le_of_ne (limit p hp) unequal
  have strict := Finset.sum_lt_sum limit ⟨p, hp, below⟩
  rw [highIncidence, Finset.sum_const, nsmul_eq_mul] at strict
  change (markedOuter G root).card < (highExterior G root).card * 4 at strict
  omega

/-- If the exterior consists of full high vertices and singleton vertices, with every leaf
marked, the singleton induced graph is cubic and each leaf uses an edge on a high vertex. -/
private theorem singleton_exterior_degree_and_capacity
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root : V}
    (outsidePopulation : (highExterior G root).card + (singleExterior G root).card = (outsideRadiusTwo G root).card)
    (markedCard : (markedOuter G root).card = 12)
    (highIncidence : (∑ y ∈ highExterior G root, (outerNeighbors G root y).card) = (markedOuter G root).card)
    (highExact : (markedOuter G root).card = 4 * (highExterior G root).card) :
    (∀ s ∈ singleExterior G root, (G.neighborFinset s ∩ singleExterior G root).card = 3) ∧
      ∀ x ∈ secondLayer G root, (G.neighborFinset x ∩ singleExterior G root).card + 1 ≤
        (G.neighborFinset x ∩ outsideRadiusTwo G root).card := by
  classical
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let high := highExterior G root
  let one := singleExterior G root
  let marked := markedOuter G root
  change high.card + one.card = outside.card at outsidePopulation
  change marked.card = 12 at markedCard
  have highOut : high ⊆ outside := Finset.filter_subset _ _
  have oneOut : one ⊆ outside := Finset.filter_subset _ _
  have highOneDisjoint : Disjoint high one := by
    apply Finset.disjoint_left.mpr
    intro x highX oneX
    have many : 3 ≤ (outerNeighbors G root x).card := (Finset.mem_filter.mp highX).2
    have alone : (outerNeighbors G root x).card = 1 := (Finset.mem_filter.mp oneX).2
    omega
  have outsideTypes : high ∪ one = outside := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset highOut oneOut)
    rw [Finset.card_union_of_disjoint highOneDisjoint, outsidePopulation]
  have allMarked : marked = outer := by
    apply Finset.eq_of_subset_of_card_le
    · unfold marked markedOuter
      exact Finset.filter_subset _ _
    · rw [markedCard, card_secondLayer G regular noSquare root]
  have highFull (p : V) (hp : p ∈ high) : (outerNeighbors G root p).card = 4 :=
    high_exterior_four_of_saturation G regular highIncidence highExact hp
  have highAdjOuter {p x : V} (hp : p ∈ high) (px : G.Adj p x) : x ∈ outer := by
    have full : outerNeighbors G root p = G.neighborFinset p := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      change (G.neighborFinset p).card ≤ (outerNeighbors G root p).card
      rw [highFull p hp, G.card_neighborFinset_eq_degree, regular]
    exact (Finset.mem_inter.mp (full.symm ▸ (G.mem_neighborFinset _ _).mpr px)).2
  have oneNeighbors (s : V) (hs : s ∈ one) : (G.neighborFinset s ∩ one).card = 3 := by
    have remaining : G.neighborFinset s ∩ one = G.neighborFinset s \ outer := by
      ext x
      constructor
      · intro hx
        obtain ⟨atS, oneX⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_sdiff.mpr ⟨atS, ((mem_outsideRadiusTwo_iff G).mp (oneOut oneX)).2.2⟩
      · intro hx
        obtain ⟨atS, notOuter⟩ := Finset.mem_sdiff.mp hx
        have sx := (G.mem_neighborFinset _ _).mp atS
        obtain ⟨sAway, sOff, sNotOuter⟩ := (mem_outsideRadiusTwo_iff G).mp (oneOut hs)
        have xAway : x ≠ root := fun eq => sOff (eq ▸ sx.symm)
        have xOff : ¬G.Adj root x := by
          intro rx
          exact sNotOuter (Finset.mem_biUnion.mpr ⟨x, (G.mem_neighborFinset _ _).mpr rx,
            Finset.mem_erase.mpr ⟨sAway, (G.mem_neighborFinset _ _).mpr sx.symm⟩⟩)
        have xOut : x ∈ outside := (mem_outsideRadiusTwo_iff G).mpr ⟨xAway, xOff, notOuter⟩
        rcases Finset.mem_union.mp (outsideTypes.symm ▸ xOut) with xHigh | xOne
        · exact (sNotOuter (highAdjOuter xHigh sx.symm)).elim
        · exact Finset.mem_inter.mpr ⟨atS, xOne⟩
    have whole := Finset.card_sdiff_add_card_inter (G.neighborFinset s) outer
    have alone : (outerNeighbors G root s).card = 1 := (Finset.mem_filter.mp hs).2
    rw [← remaining, G.card_neighborFinset_eq_degree, regular] at whole
    change (G.neighborFinset s ∩ one).card + (outerNeighbors G root s).card = 4 at whole
    omega
  have outerCapacity (x : V) (hx : x ∈ outer) :
      (G.neighborFinset x ∩ one).card + 1 ≤ (G.neighborFinset x ∩ outside).card := by
    obtain ⟨_, p, hp, xp⟩ := Finset.mem_filter.mp (allMarked.symm ▸ hx)
    have present : p ∈ G.neighborFinset x ∩ outside :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xp, highOut hp⟩
    have subset : G.neighborFinset x ∩ one ⊆ (G.neighborFinset x ∩ outside).erase p := by
      intro y hy
      obtain ⟨atX, oneY⟩ := Finset.mem_inter.mp hy
      have different : y ≠ p := fun eq => Finset.disjoint_left.mp highOneDisjoint hp (eq ▸ oneY)
      exact Finset.mem_erase.mpr ⟨different, Finset.mem_inter.mpr ⟨atX, oneOut oneY⟩⟩
    have limited := (Finset.card_le_card subset)
    rw [Finset.card_erase_of_mem present] at limited
    have positive := Finset.card_pos.mpr ⟨p, present⟩
    omega
  exact ⟨oneNeighbors, outerCapacity⟩


/-- At order thirty-two, every exterior vertex with one second-layer neighbor has three
neighbors of its own kind. Their twelve second-layer neighbors are distinct. -/
private theorem singleton_exterior_at_order_thirty_two
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (small : Fintype.card V ≤ 32) (root : V) :
    (singleExterior G root).card = 12 ∧
      (∀ s ∈ singleExterior G root, (G.neighborFinset s ∩ singleExterior G root).card = 3) ∧
      (∀ x ∈ secondLayer G root, (G.neighborFinset x ∩ singleExterior G root).card ≤ 1) := by
  classical
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let high := highExterior G root
  let two := mediumExterior G root
  let one := singleExterior G root
  let marked := markedOuter G root
  let unmarked := unmarkedOuter G root
  obtain ⟨population, highIncidence, covers, totalEdges⟩ := exterior_counts G noSquare noTriangle noEight root
  change high.card + two.card + one.card ≤ outside.card at population
  change (∑ y ∈ high, (outerNeighbors G root y).card) = marked.card at highIncidence
  change (edgesBetween G outer outside).card = marked.card + 2 * two.card + one.card at totalEdges
  have highUpper : marked.card ≤ 4 * high.card := by
    rw [← highIncidence]
    calc
      _ ≤ ∑ _y ∈ high, 4 := Finset.sum_le_sum (fun y _ => outerNeighbors_card_le_four G regular root y)
      _ = _ := by simp [Nat.mul_comm]
  have unmarkedCount : unmarked.card + marked.card = 12 := card_unmarked_add_marked G regular noSquare root
  have firstCapacity : 4 * two.card ≤ 3 * unmarked.card :=
    medium_exterior_capacity G noSquare noTriangle noEight (root := root) unmarked 3 (by
      intro x hx
      exact outer_vertex_has_at_most_three_exterior_neighbors G regular (Finset.mem_sdiff.mp hx).1) covers
  have demand : 24 ≤ (edgesBetween G outer outside).card :=
    external_edges_lower_bound G regular noSquare noTriangle noEight root
  have order : outside.card + 17 = Fintype.card V :=
    outside_card_add_seventeen G regular noSquare noTriangle root
  have exteriorExact : (edgesBetween G outer outside).card = 24 ∧ outside.card = 15 ∧
      marked.card = 4 * high.card ∧ 4 * two.card + 3 * marked.card = 36 ∧
      high.card + two.card + one.card = 15 := by omega
  obtain ⟨edgeExact, outsideCard, highExact, mediumExact, allCount⟩ := exteriorExact
  have outerUpper : (edgesBetween G outer outer).card ≤ 12 :=
    outer_edges_card_le_twelve G regular noSquare noTriangle noEight root
  have outerDemand : 48 ≤ 12 + (edgesBetween G outer outer).card + (edgesBetween G outer outside).card :=
    outer_degree_count G regular noSquare noTriangle root
  have outerExact : (edgesBetween G outer outer).card = 12 := by omega
  have leavesCap (x : V) (hx : x ∈ outer) : (G.neighborFinset x ∩ outside).card ≤ 2 := by
    obtain ⟨y, hy, xy⟩ := outer_has_neighbor_at_capacity G regular noSquare noTriangle noEight outerExact hx
    exact outer_vertex_has_at_most_two_exterior_neighbors G regular noTriangle hx hy xy
  have secondCapacity : 3 * two.card ≤ 2 * unmarked.card :=
    medium_exterior_capacity G noSquare noTriangle noEight (root := root) unmarked 2 (by
      intro x hx
      exact leavesCap x (Finset.mem_sdiff.mp hx).1) covers
  have counts : high.card = 3 ∧ one.card = 12 ∧ marked.card = 12 := by omega
  obtain ⟨highCard, oneCard, markedCard⟩ := counts
  have allTypes : high.card + one.card = outside.card := by omega
  obtain ⟨oneNeighbors, capOf⟩ := singleton_exterior_degree_and_capacity G regular noSquare
    (root := root) allTypes markedCard highIncidence highExact
  refine ⟨oneCard, oneNeighbors, ?_⟩
  intro x hx
  have regularCap := leavesCap x hx
  have limited := capOf x hx
  change (G.neighborFinset x ∩ one).card + 1 ≤ (G.neighborFinset x ∩ outside).card at limited
  change (G.neighborFinset x ∩ one).card ≤ 1
  omega

/-- When there is no eight-cycle, two-neighbor exterior vertices pair leaves in stars. The
unshared endpoints of those stars and the high exterior incidences force at least fifteen
vertices outside each radius-two ball. -/
theorem four_regular_no_eight_order_at_least_thirty_two [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 32 ≤ Fintype.card V := by
  classical
  obtain ⟨root⟩ := ‹Nonempty V›
  obtain ⟨population, highIncidence, covers, totalEdges⟩ := exterior_counts G noSquare noTriangle noEight root
  have highUpper : (markedOuter G root).card ≤ 4 * (highExterior G root).card := by
    rw [← highIncidence]
    calc
      _ ≤ ∑ _y ∈ highExterior G root, 4 :=
        Finset.sum_le_sum (fun y _ => outerNeighbors_card_le_four G regular root y)
      _ = _ := by simp [Nat.mul_comm]
  have countUnmarked := card_unmarked_add_marked G regular noSquare root
  have capacity := medium_exterior_capacity G noSquare noTriangle noEight (root := root)
    (unmarkedOuter G root) 3 (by
      intro x hx
      exact outer_vertex_has_at_most_three_exterior_neighbors G regular (Finset.mem_sdiff.mp hx).1) covers
  have demand := external_edges_lower_bound G regular noSquare noTriangle noEight root
  have order := outside_card_add_seventeen G regular noSquare noTriangle root
  omega

theorem four_regular_no_eight_order_at_least_twenty_eight [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 28 ≤ Fintype.card V :=
  (by decide : 28 ≤ 32).trans
    (four_regular_no_eight_order_at_least_thirty_two G regular noSquare noTriangle noEight)

theorem eight_cycle_for_order_le_twenty_seven [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 27) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_twenty_eight G regular noSquare noTriangle absent
  omega

theorem eight_cycle_for_order_le_thirty_one [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 31) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_thirty_two G regular noSquare noTriangle absent
  omega

/-- Second-layer attachments to the endpoints of a two-edge exterior path make an eight-cycle
when the attachments belong to different branches. -/
private theorem eight_cycle_of_three_exterior_vertices
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b x y s t u : V} (ha : G.Adj root a) (hb : G.Adj root b) (different : a ≠ b)
    (atA : x ∈ branch G root a) (atB : y ∈ branch G root b)
    (sOut : s ∈ outsideRadiusTwo G root) (tOut : t ∈ outsideRadiusTwo G root)
    (uOut : u ∈ outsideRadiusTwo G root) (su : s ≠ u)
    (sx : G.Adj s x) (uy : G.Adj u y) (st : G.Adj s t) (tu : G.Adj t u) : cycleGraph 8 ⊑ G := by
  have xOuter : x ∈ secondLayer G root := Finset.mem_biUnion.mpr ⟨a, (G.mem_neighborFinset _ _).mpr ha, atA⟩
  have yOuter : y ∈ secondLayer G root := Finset.mem_biUnion.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hb, atB⟩
  have outer_off {v : V} (hv : v ∈ secondLayer G root) : v ≠ root ∧ ¬G.Adj root v := by
    constructor
    · exact fun eq => center_not_mem_secondLayer G root (eq ▸ hv)
    · intro adj
      exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
        ((G.mem_neighborFinset _ _).mpr adj) hv
  have separate {v : V} (hv : v ∈ outsideRadiusTwo G root) : v ≠ x ∧ v ≠ y := by
    have notOuter := ((mem_outsideRadiusTwo_iff G).mp hv).2.2
    exact ⟨fun eq => notOuter (eq.symm ▸ xOuter), fun eq => notOuter (eq.symm ▸ yOuter)⟩
  have stNe := st.ne
  have tuNe := tu.ne
  have sxNe := separate sOut
  have txNe := separate tOut
  have uxNe := separate uOut
  have xyNe := branch_vertex_ne_of_near G noSquare ha hb different atA atB
  let labels : Fin 5 → V := ![x, s, t, u, y]
  let path : Fin 5 ↪ V := ⟨labels, by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [labels] at eq ⊢ <;> grind only⟩
  have off (i : Fin 5) : path i ≠ root ∧ ¬G.Adj root (path i) := by
    fin_cases i
    · exact outer_off xOuter
    · exact ⟨((mem_outsideRadiusTwo_iff G).mp sOut).1, ((mem_outsideRadiusTwo_iff G).mp sOut).2.1⟩
    · exact ⟨((mem_outsideRadiusTwo_iff G).mp tOut).1, ((mem_outsideRadiusTwo_iff G).mp tOut).2.1⟩
    · exact ⟨((mem_outsideRadiusTwo_iff G).mp uOut).1, ((mem_outsideRadiusTwo_iff G).mp uOut).2.1⟩
    · exact outer_off yOuter
  have chain (i : Fin 4) : G.Adj (path i.castSucc) (path i.succ) := by
    fin_cases i
    · exact sx.symm
    · exact st
    · exact tu
    · exact uy
  exact eight_cycle_of_path_off_root G ha hb different path (fun i => (off i).1) (fun i => (off i).2) chain
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase atA))
    ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase atB))

/-- A cubic induced graph among the exterior singleton vertices cannot fit even when an outer
leaf has room for two singleton neighbors. -/
private theorem no_cubic_singleton_exterior_configuration
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (nonempty : (singleExterior G root).Nonempty)
    (cubic : ∀ s ∈ singleExterior G root, (G.neighborFinset s ∩ singleExterior G root).card = 3)
    (twoPerOuter : ∀ x ∈ secondLayer G root, (G.neighborFinset x ∩ singleExterior G root).card ≤ 2) : False := by
  classical
  let one := singleExterior G root
  let friends (s : V) := G.neighborFinset s ∩ one
  have inFriends {s t : V} : t ∈ friends s ↔ G.Adj s t ∧ t ∈ one := by simp [friends, G.mem_neighborFinset]
  have outside {s : V} (hs : s ∈ one) : s ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp hs).1
  have attachment {s : V} (hs : s ∈ one) : (outerNeighbors G root s).Nonempty := by
    have alone : (outerNeighbors G root s).card = 1 := (Finset.mem_filter.mp hs).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨s, hs⟩ := nonempty
  obtain ⟨leaf, leafAtS⟩ := attachment hs
  obtain ⟨sToLeaf, outerLeaf⟩ := (mem_outerNeighbors_iff G).mp leafAtS
  obtain ⟨a, ha, arm⟩ := Finset.mem_biUnion.mp outerLeaf
  have nearA := (G.mem_neighborFinset _ _).mp ha
  let next := friends s
  let successors (t : V) := (friends t).erase s
  let second := next.biUnion successors
  have notSecond : s ∉ second := by
    intro present
    obtain ⟨p, _, atP⟩ := Finset.mem_biUnion.mp present
    exact (Finset.mem_erase.mp atP).1 rfl
  have nextCard : next.card = 3 := cubic s hs
  have eachTwo (p : V) (hp : p ∈ next) : (successors p).card = 2 := by
    obtain ⟨sp, pOne⟩ := inFriends.mp hp
    have atP : s ∈ friends p := inFriends.mpr ⟨sp.symm, hs⟩
    have cardP : (friends p).card = 3 := cubic p pOne
    change ((friends p).erase s).card = 2
    rw [Finset.card_erase_of_mem atP, cardP]
  have disjoint : (↑next : Set V).PairwiseDisjoint successors := by
    intro p hp q hq different
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    have sp := (inFriends.mp hp).1
    have sq := (inFriends.mp hq).1
    obtain ⟨zs, pz⟩ := Finset.mem_erase.mp hz
    have qz := (inFriends.mp (Finset.mem_of_mem_erase hz')).1
    exact (noSquare s p z q sp (inFriends.mp pz).1 qz.symm sq.symm).elim
      (fun sz => zs sz.symm) different
  have secondCard : second.card = 6 := by
    change (next.biUnion successors).card = 6
    rw [Finset.card_biUnion disjoint]
    calc
      _ = ∑ _p ∈ next, 2 := Finset.sum_congr rfl eachTwo
      _ = _ := by simp [nextCard]
  let attached := (branch G root a).biUnion friends
  have attachedCard : attached.card ≤ 6 := by
    calc
      _ ≤ ∑ x ∈ branch G root a, (friends x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ branch G root a, 2 := by
        apply Finset.sum_le_sum
        intro x hx
        exact twoPerOuter x (Finset.mem_biUnion.mpr ⟨a, ha, hx⟩)
      _ = _ := by simp [card_branch G regular nearA]
  have included : insert s second ⊆ attached := by
    intro u hu
    rcases Finset.mem_insert.mp hu with equal | inSecond
    · subst u
      exact Finset.mem_biUnion.mpr ⟨leaf, arm, inFriends.mpr ⟨sToLeaf.symm, hs⟩⟩
    obtain ⟨t, ht, inSuccessors⟩ := Finset.mem_biUnion.mp inSecond
    obtain ⟨st, tOne⟩ := inFriends.mp ht
    obtain ⟨us, uAtT⟩ := Finset.mem_erase.mp inSuccessors
    obtain ⟨tu, uOne⟩ := inFriends.mp uAtT
    obtain ⟨leafU, atU⟩ := attachment uOne
    obtain ⟨uToLeaf, outerU⟩ := (mem_outerNeighbors_iff G).mp atU
    obtain ⟨b, hb, otherArm⟩ := Finset.mem_biUnion.mp outerU
    have equal : a = b := by
      by_contra different
      exact noEight (eight_cycle_of_three_exterior_vertices G noSquare noTriangle nearA
        ((G.mem_neighborFinset _ _).mp hb) different arm otherArm (outside hs) (outside tOne) (outside uOne)
        us.symm sToLeaf uToLeaf st tu)
    exact Finset.mem_biUnion.mpr ⟨leafU, equal.symm ▸ otherArm, inFriends.mpr ⟨uToLeaf.symm, uOne⟩⟩
  have fits := (Finset.card_le_card included).trans attachedCard
  rw [Finset.card_insert_of_notMem notSecond, secondCard] at fits
  omega

theorem four_regular_no_eight_order_at_least_thirty_three [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 33 ≤ Fintype.card V := by
  by_contra notLarge
  have small : Fintype.card V ≤ 32 := by omega
  obtain ⟨root⟩ := ‹Nonempty V›
  obtain ⟨size, inducedDegree, onePerOuter⟩ :=
    singleton_exterior_at_order_thirty_two G regular noSquare noTriangle noEight small root
  exact no_cubic_singleton_exterior_configuration G regular noSquare noTriangle noEight
    (Finset.card_pos.mp (by omega)) inducedDegree (fun x hx => (onePerOuter x hx).trans (by decide))

/-- A four-regular graph of order at most thirty-two and girth at least five contains an eight-cycle. -/
theorem eight_cycle_for_order_le_thirty_two [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 32) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_thirty_three G regular noSquare noTriangle absent
  omega

omit [Fintype V] [DecidableEq V] in
private theorem ordered_edges_even (s : Finset V) : 2 ∣ (edgesBetween G s s).card := by
  classical
  let edges := edgesBetween G s s
  let reverse (e : ↥edges) : ↥edges := ⟨(e.1.2, e.1.1), by
    obtain ⟨inside, adj⟩ := Finset.mem_filter.mp e.2
    obtain ⟨first, second⟩ := Finset.mem_product.mp inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨second, first⟩, adj.symm⟩⟩
  let swap : Equiv.Perm ↥edges :=
    ⟨reverse, reverse, fun e => Subtype.ext rfl, fun e => Subtype.ext rfl⟩
  have period : swap ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    apply Equiv.ext
    intro e
    exact Subtype.ext rfl
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra notEven
  rw [← Fintype.card_coe] at notEven
  obtain ⟨e, fixed⟩ := Equiv.Perm.exists_fixed_point_of_prime notEven period
  have eq := congrArg (fun p : ↥edges => p.1.1) fixed
  have adj : G.Adj e.1.1 e.1.2 := (Finset.mem_filter.mp e.2).2
  exact adj.ne eq.symm

/-- A triangle-free and square-free graph on at most four vertices has at most three edges. -/
private theorem ordered_edges_of_four_vertices_le_six
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (s : Finset V) (small : s.card ≤ 4) : (edgesBetween G s s).card ≤ 6 := by
  classical
  let neighbors (x : V) := G.neighborFinset x ∩ s
  have mem_neighbors {x y : V} : y ∈ neighbors x ↔ G.Adj x y ∧ y ∈ s := by
    simp [neighbors, G.mem_neighborFinset]
  have even := ordered_edges_even G s
  rw [card_edgesBetween] at even ⊢
  change 2 ∣ ∑ x ∈ s, (neighbors x).card at even
  change ∑ x ∈ s, (neighbors x).card ≤ 6
  by_contra beyond
  have inside_erase (x : V) : neighbors x ⊆ s.erase x := by
    intro y hy
    obtain ⟨xy, ys⟩ := mem_neighbors.mp hy
    exact Finset.mem_erase.mpr ⟨xy.ne.symm, ys⟩
  have each_at_most_two (x : V) (hx : x ∈ s) : (neighbors x).card ≤ 2 := by
    by_contra h
    have erase_card : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
    have both : (neighbors x).card ≤ (s.erase x).card := Finset.card_le_card (inside_erase x)
    have equal : neighbors x = s.erase x := Finset.eq_of_subset_of_card_le (inside_erase x) (by omega)
    have other_bound (y : V) (hy : y ∈ s.erase x) : (neighbors y).card ≤ 1 := by
      have subset : neighbors y ⊆ {x} := by
        intro z hz
        obtain ⟨yz, zs⟩ := mem_neighbors.mp hz
        by_contra absent
        have zx : z ≠ x := fun e => absent (Finset.mem_singleton.mpr e)
        have xz := (mem_neighbors.mp (equal.symm ▸ Finset.mem_erase.mpr ⟨zx, zs⟩)).1
        exact noTriangle x y z (mem_neighbors.mp (equal.symm ▸ hy)).1 yz xz.symm
      simpa only [Finset.card_singleton] using Finset.card_le_card subset
    have other_sum : (∑ y ∈ s.erase x, (neighbors y).card) ≤ (s.erase x).card := by
      simpa using Finset.sum_le_sum other_bound
    have whole := Finset.sum_erase_add s (fun y => (neighbors y).card) hx
    omega
  have sum_bound : (∑ x ∈ s, (neighbors x).card) ≤ 2 * s.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum each_at_most_two
  have full : s.card = 4 := by omega
  have each_two (x : V) (hx : x ∈ s) : (neighbors x).card = 2 := by
    by_contra h
    have strict := Finset.sum_lt_sum each_at_most_two
      ⟨x, hx, lt_of_le_of_ne (each_at_most_two x hx) h⟩
    simp only [Finset.sum_const, nsmul_eq_mul, full] at strict
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, c, bc, pair⟩ := Finset.card_eq_two.mp (each_two a ha)
  have abMem : b ∈ neighbors a := pair.symm ▸ (Finset.mem_insert_self b {c})
  have acMem : c ∈ neighbors a := pair.symm ▸ (by simp : c ∈ ({b, c} : Finset V))
  obtain ⟨ab, hb⟩ := mem_neighbors.mp abMem
  obtain ⟨ac, hc⟩ := mem_neighbors.mp acMem
  have noBC : ¬ G.Adj b c := fun edge => noTriangle a b c ab edge ac.symm
  let used : Finset V := {a, b, c}
  have used_subset : used ⊆ s := by
    simp [used, Finset.insert_subset_iff, ha, hb, hc]
  have used_card : used.card = 3 := by
    simp [used, Finset.card_insert_of_notMem, ab.ne, ac.ne, bc]
  have one_left : (s \ used).card ≤ 1 := by
    have count := Finset.card_sdiff_add_card_eq_card used_subset
    omega
  have another (x y : V) (hx : x ∈ s) (avoidOther : ¬ G.Adj x y) (names : ({a, x, y} : Finset V) = used) :
      ∃ z ∈ s \ used, G.Adj x z := by
    obtain ⟨z, hz, different⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset V).card < (neighbors x).card by simp [each_two x hx])
    obtain ⟨xz, zs⟩ := mem_neighbors.mp hz
    have za : z ≠ a := by simpa using different
    have zx := xz.ne.symm
    have zy : z ≠ y := fun eq => avoidOther (eq ▸ xz)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨zs, by simp [← names, za, zx, zy]⟩, xz⟩
  obtain ⟨u, hu, bu⟩ := another b c hb noBC rfl
  obtain ⟨v, hv, cv⟩ := another c b hc (fun edge => noBC edge.symm) (by
    simp only [used, Finset.pair_comm c b])
  have same := Finset.card_le_one.mp one_left u hu v hv
  have au : a ≠ u := by
    intro eq
    exact (Finset.mem_sdiff.mp hu).2 (eq ▸ (Finset.mem_insert_self a {b, c}))
  exact (noSquare a b u c ab bu (same.symm ▸ cv).symm ac.symm).elim au bc

private def branchesTouch (root a b : V) : Prop :=
  ∃ x ∈ branch G root a, ∃ y ∈ branch G root b, G.Adj x y

/-- With at least eight ordered edges in the second layer, each active branch has a unique
partner if there is no eight-cycle. -/
private theorem unique_branch_destination_of_eight_edges
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (large : 8 ≤ (edgesBetween G (secondLayer G root) (secondLayer G root)).card)
    {a b c : V} (ha : a ∈ G.neighborFinset root) (hb : b ∈ G.neighborFinset root)
    (hc : c ∈ G.neighborFinset root)
    (ab : branchesTouch G root a b) (ac : branchesTouch G root a c) : b = c := by
  classical
  let parents := G.neighborFinset root
  let outer := secondLayer G root
  let between (p q : V) := edgesBetween G (branch G root p) (branch G root q)
  have parentsCard : parents.card = 4 := by
    rw [show parents = G.neighborFinset root from rfl, G.card_neighborFinset_eq_degree, regular]
  have near {p : V} (hp : p ∈ parents) : G.Adj root p := (G.mem_neighborFinset _ _).mp hp
  have along {p x : V} (hx : x ∈ branch G root p) : G.Adj p x :=
    (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase hx)
  have toOuter {p x : V} (hp : p ∈ parents) (hx : x ∈ branch G root p) : x ∈ outer :=
    Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
  have reverse {p q : V} (inContact : branchesTouch G root p q) : branchesTouch G root q p := by
    obtain ⟨x, hx, y, hy, xy⟩ := inContact
    exact ⟨y, hy, x, hx, xy.symm⟩
  have contactDistinct {p q : V} (inContact : branchesTouch G root p q) : p ≠ q := by
    intro equal
    subst q
    obtain ⟨x, hx, y, hy, xy⟩ := inContact
    exact noTriangle p x y (along hx) xy (along hy).symm
  have edgeData {p q : V} {e : V × V} (he : e ∈ between p q) :
      e.1 ∈ branch G root p ∧ e.2 ∈ branch G root q ∧ G.Adj e.1 e.2 := by
    simpa [between, edgesBetween, and_assoc] using he
  have toEdge {p q x y : V} (hx : x ∈ branch G root p) (hy : y ∈ branch G root q)
      (xy : G.Adj x y) : (x, y) ∈ between p q :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, xy⟩
  have sharedSource {p q r x y u v : V} (hp : p ∈ parents) (hq : q ∈ parents) (hr : r ∈ parents)
      (qr : q ≠ r) (hx : x ∈ branch G root p) (hy : y ∈ branch G root p)
      (hu : u ∈ branch G root q) (hv : v ∈ branch G root r) (xu : G.Adj x u) (yv : G.Adj y v) : x = y := by
    by_contra different
    have pq := contactDistinct ⟨x, hx, u, hu, xu⟩
    have pr := contactDistinct ⟨y, hy, v, hv, yv⟩
    exact noEight (eight_cycle_of_split_branch G noSquare noTriangle (near hq) (near hp) (near hr)
      pq.symm qr pr hu hx hy hv different xu.symm yv)
  have doubled : ∃ p ∈ parents, ∃ q ∈ parents, 1 < (between p q).card := by
    by_contra absent
    have oneEach (p : V) (hp : p ∈ parents) (q : V) (hq : q ∈ parents) : (between p q).card ≤ 1 :=
      Nat.le_of_not_lt (fun enough => absent ⟨p, hp, q, hq, enough⟩)
    have oneSource {p x y u v : V} (hp : p ∈ parents) (hx : x ∈ branch G root p)
        (hy : y ∈ branch G root p) (hu : u ∈ outer) (hv : v ∈ outer)
        (xu : G.Adj x u) (yv : G.Adj y v) : x = y := by
      obtain ⟨q, hq, qu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨r, hr, rv⟩ := Finset.mem_biUnion.mp hv
      by_cases agreement : q = r
      · subst r
        exact congrArg Prod.fst (Finset.card_le_one.mp (oneEach p hp q hq)
          _ (toEdge hx qu xu) _ (toEdge hy rv yv))
      · exact sharedSource hp hq hr agreement hx hy qu rv xu yv
    let active := outer.filter (fun x => ∃ y ∈ outer, G.Adj x y)
    have activeParent (x : ↥active) : ∃ p ∈ parents, x.1 ∈ branch G root p :=
      Finset.mem_biUnion.mp (Finset.mem_filter.mp x.2).1
    let parent (x : ↥active) : ↥parents :=
      ⟨Classical.choose (activeParent x), (Classical.choose_spec (activeParent x)).1⟩
    have injective : Function.Injective parent := by
      intro x y eq
      obtain ⟨u, hu, xu⟩ := (Finset.mem_filter.mp x.2).2
      obtain ⟨v, hv, yv⟩ := (Finset.mem_filter.mp y.2).2
      have agreed : (parent x).1 = (parent y).1 := congrArg Subtype.val eq
      have xIn : x.1 ∈ branch G root (parent x).1 := (Classical.choose_spec (activeParent x)).2
      have yIn : y.1 ∈ branch G root (parent y).1 := (Classical.choose_spec (activeParent y)).2
      exact Subtype.ext (oneSource (parent x).2 xIn (agreed.symm ▸ yIn) hu hv xu yv)
    have activeSmall : active.card ≤ 4 := by
      simpa only [Fintype.card_coe, parentsCard] using Fintype.card_le_of_injective parent injective
    have edgeSubset : edgesBetween G outer outer ⊆ edgesBetween G active active := by
      intro e he
      obtain ⟨both, adj⟩ := Finset.mem_filter.mp he
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp both
      have xActive : e.1 ∈ active := Finset.mem_filter.mpr ⟨hx, e.2, hy, adj⟩
      have yActive : e.2 ∈ active := Finset.mem_filter.mpr ⟨hy, e.1, hx, adj.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨xActive, yActive⟩, adj⟩
    have smaller := ordered_edges_of_four_vertices_le_six G noSquare noTriangle active activeSmall
    have bound : (edgesBetween G outer outer).card ≤ 6 := (Finset.card_le_card edgeSubset).trans smaller
    change 8 ≤ (edgesBetween G outer outer).card at large
    omega
  have onlyPartner {p q r : V} (hp : p ∈ parents) (hq : q ∈ parents) (hr : r ∈ parents)
      (multiple : 1 < (between p q).card) (pr : branchesTouch G root p r) : r = q := by
    by_contra different
    obtain ⟨x, hx, y, hy, xy⟩ := pr
    have single : (between p q).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro e he f hf
      obtain ⟨eSrc, eDst, eAdj⟩ := edgeData he
      obtain ⟨fSrc, fDst, fAdj⟩ := edgeData hf
      have es := sharedSource hp hq hr (fun eq => different eq.symm) eSrc hx eDst hy eAdj xy
      have fs := sharedSource hp hq hr (fun eq => different eq.symm) fSrc hx fDst hy fAdj xy
      have sourcesEqual : e.1 = f.1 := es.trans fs.symm
      have neq : e.1 ≠ q := by
        intro eq
        exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
          hq (eq ▸ toOuter hp eSrc)
      have targetsEqual := neighbor_in_branch_unique G noSquare neq eDst fDst eAdj (sourcesEqual.symm ▸ fAdj)
      exact Prod.ext sourcesEqual targetsEqual
    omega
  obtain ⟨p, hp, q, hq, multiple⟩ := doubled
  have reversed : 1 < (between q p).card := by
    change 1 < (edgesBetween G (branch G root q) (branch G root p)).card
    rw [swap_card_edgesBetween G (branch G root q) (branch G root p)]
    exact multiple
  have pq : p ≠ q := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (between p q).card by omega)
    obtain ⟨source, target, adj⟩ := edgeData he
    exact contactDistinct ⟨e.1, source, e.2, target, adj⟩
  by_cases ap : a = p
  · subst a
    exact (onlyPartner hp hq hb multiple ab).trans (onlyPartner hp hq hc multiple ac).symm
  by_cases aq : a = q
  · subst a
    exact (onlyPartner hq hp hb reversed ab).trans (onlyPartner hq hp hc reversed ac).symm
  have bp : b ≠ p := fun eq => aq (onlyPartner hp hq ha multiple (eq ▸ reverse ab))
  have bq : b ≠ q := fun eq => ap (onlyPartner hq hp ha reversed (eq ▸ reverse ab))
  have cp : c ≠ p := fun eq => aq (onlyPartner hp hq ha multiple (eq ▸ reverse ac))
  have cq : c ≠ q := fun eq => ap (onlyPartner hq hp ha reversed (eq ▸ reverse ac))
  have aNotB := contactDistinct ab
  have aNotC := contactDistinct ac
  by_contra bc
  have subset : ({p, q, a, b, c} : Finset V) ⊆ parents := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq, ha, hb, hc⟩
  have pa : p ≠ a := fun eq => ap eq.symm
  have qa : q ≠ a := fun eq => aq eq.symm
  have five : ({p, q, a, b, c} : Finset V).card = 5 := by
    simp [Finset.card_insert_of_notMem, pq, pa, qa, bp.symm, bq.symm, cp.symm, cq.symm, aNotB, aNotC, bc]
  have impossible := Finset.card_le_card subset
  omega

private theorem exterior_edges_le_outside_add_nine
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (root : V) :
    (edgesBetween G (secondLayer G root) (outsideRadiusTwo G root)).card ≤
      (outsideRadiusTwo G root).card + 9 := by
  obtain ⟨population, highIncidence, covers, totalEdges⟩ := exterior_counts G noSquare noTriangle noEight root
  have highUpper : (markedOuter G root).card ≤ 4 * (highExterior G root).card := by
    rw [← highIncidence]
    calc
      _ ≤ ∑ _y ∈ highExterior G root, 4 :=
        Finset.sum_le_sum (fun y _ => outerNeighbors_card_le_four G regular root y)
      _ = _ := by simp [Nat.mul_comm]
  have countUnmarked := card_unmarked_add_marked G regular noSquare root
  have capacity := medium_exterior_capacity G noSquare noTriangle noEight (root := root)
    (unmarkedOuter G root) 3 (by
      intro x hx
      exact outer_vertex_has_at_most_three_exterior_neighbors G regular (Finset.mem_sdiff.mp hx).1) covers
  omega

/-- At most thirty-three vertices leave so little space that every second layer reaches its
ordered inner edge bound if there is no eight-cycle. -/
private theorem ordered_internal_edges_eq_twelve_of_order_le_thirty_three
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (small : Fintype.card V ≤ 33) (root : V) :
    (edgesBetween G (secondLayer G root) (secondLayer G root)).card = 12 := by
  have outside := outside_card_add_seventeen G regular noSquare noTriangle root
  have exteriorUpper := exterior_edges_le_outside_add_nine G regular noSquare noTriangle noEight root
  have degreeCount := outer_degree_count G regular noSquare noTriangle root
  have innerBound := outer_edges_card_le_twelve G regular noSquare noTriangle noEight root
  have paired := ordered_edges_even G (secondLayer G root)
  omega

private def DirectedPentagon (G : SimpleGraph V) :=
  {labels : Fin 5 ↪ V // ∀ i, G.Adj (labels i) (labels (i + 1))}

omit [Fintype V] [DecidableEq V] in
private theorem directed_pentagons_divisible_by_five (G : SimpleGraph V)
    [Fintype (DirectedPentagon G)] : 5 ∣ Fintype.card (DirectedPentagon G) := by
  classical
  let rotate (k : Fin 5) (c : DirectedPentagon G) : DirectedPentagon G :=
    ⟨(Equiv.addRight k).toEmbedding.trans c.1, fun i => by
      change G.Adj (c.1 (i + k)) (c.1 ((i + 1) + k))
      rw [show i + 1 + k = i + k + 1 by ac_rfl]
      exact c.2 (i + k)⟩
  have combine (j k : Fin 5) (c : DirectedPentagon G) : rotate j (rotate k c) = rotate (j + k) c := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change c.1 (i + j + k) = c.1 (i + (j + k))
    rw [add_assoc]
  let f : Function.End (DirectedPentagon G) := rotate 1
  have order : f ^ 5 = 1 := by
    funext c
    change rotate 1 (rotate 1 (rotate 1 (rotate 1 (rotate 1 c)))) = c
    rw [combine, combine, combine, combine]
    change rotate 0 c = c
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change c.1 (i + 0) = c.1 i
    rw [add_zero]
  let : IsEmpty (Function.fixedPoints f) := by
    constructor
    intro c
    have fixed : rotate 1 c.1 = c.1 := c.2
    have atZero := congrArg (fun p : DirectedPentagon G => p.1 (0 : Fin 5)) fixed
    change c.1.1 1 = c.1.1 0 at atZero
    exact (by decide : (1 : Fin 5) ≠ 0) (c.1.1.injective atZero)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have modulo := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) (f := f) (by simpa using order)
  have zero : Fintype.card (Function.fixedPoints f) = 0 := Fintype.card_of_isEmpty
  exact Nat.modEq_zero_iff_dvd.mp (zero ▸ modulo)

/-- The start and the oriented middle edge determine an oriented pentagon. -/
private noncomputable def directedPentagonEdgeEquiv
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    DirectedPentagon G ≃ Σ root : V, ↥(edgesBetween G (secondLayer G root) (secondLayer G root)) := by
  classical
  have inOuter {root a x : V} (ra : G.Adj root a) (ax : G.Adj a x) (away : x ≠ root) :
      x ∈ secondLayer G root := Finset.mem_biUnion.mpr
    ⟨a, (G.mem_neighborFinset _ _).mpr ra, Finset.mem_erase.mpr ⟨away, (G.mem_neighborFinset _ _).mpr ax⟩⟩
  have parentUnique {root a b x : V} (ra : G.Adj root a) (ax : G.Adj a x)
      (rb : G.Adj root b) (bx : G.Adj b x) (away : x ≠ root) : a = b :=
    (noSquare root a x b ra ax bx.symm rb.symm).resolve_left away.symm
  let entry (c : DirectedPentagon G) :
      Σ root : V, ↥(edgesBetween G (secondLayer G root) (secondLayer G root)) :=
    ⟨c.1 0, ⟨(c.1 2, c.1 3), by
      have first : c.1 2 ∈ secondLayer G (c.1 0) :=
        inOuter (c.2 0) (c.2 1) (fun eq => (by decide : (2 : Fin 5) ≠ 0) (c.1.injective eq))
      have second : c.1 3 ∈ secondLayer G (c.1 0) :=
        inOuter (c.2 4).symm (c.2 3).symm (fun eq => (by decide : (3 : Fin 5) ≠ 0) (c.1.injective eq))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨first, second⟩, c.2 2⟩⟩⟩
  refine Equiv.ofBijective entry ⟨?_, ?_⟩
  · intro c d equal
    have sameRoot : c.1 0 = d.1 0 := congrArg Sigma.fst equal
    have sameFirst : c.1 2 = d.1 2 := congrArg (fun p => p.2.1.1) equal
    have sameSecond : c.1 3 = d.1 3 := congrArg (fun p => p.2.1.2) equal
    have rootD₁ : G.Adj (c.1 0) (d.1 1) := sameRoot.symm ▸ d.2 0
    have atD₁ : G.Adj (d.1 1) (c.1 2) := sameFirst.symm ▸ d.2 1
    have rootD₄ : G.Adj (c.1 0) (d.1 4) := sameRoot.symm ▸ (d.2 4).symm
    have atD₄ : G.Adj (d.1 4) (c.1 3) := sameSecond.symm ▸ (d.2 3).symm
    have parentFirst : c.1 1 = d.1 1 :=
      parentUnique (c.2 0) (c.2 1) rootD₁ atD₁ (fun eq => (by decide : (2 : Fin 5) ≠ 0) (c.1.injective eq))
    have parentSecond : c.1 4 = d.1 4 := parentUnique (c.2 4).symm (c.2 3).symm rootD₄ atD₄
      (fun eq => (by decide : (3 : Fin 5) ≠ 0) (c.1.injective eq))
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact sameRoot
    · exact parentFirst
    · exact sameFirst
    · exact sameSecond
    · exact parentSecond
  · intro ⟨root, ⟨⟨u, v⟩, edge⟩⟩
    obtain ⟨onSecondLayer, uv⟩ := Finset.mem_filter.mp edge
    obtain ⟨outerU, outerV⟩ := Finset.mem_product.mp onSecondLayer
    obtain ⟨a, nearA, armU⟩ := Finset.mem_biUnion.mp outerU
    obtain ⟨b, nearB, armV⟩ := Finset.mem_biUnion.mp outerV
    have ra := (G.mem_neighborFinset _ _).mp nearA
    have rb := (G.mem_neighborFinset _ _).mp nearB
    have au := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase armU)
    have bv := (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase armV)
    have distinctParents : a ≠ b := fun eq => noTriangle a u v au uv (eq.symm ▸ bv.symm)
    have noRoot (x : V) (hx : x ∈ secondLayer G root) : root ≠ x := fun eq =>
      center_not_mem_secondLayer G root (eq.symm ▸ hx)
    have separated {x y : V} (hx : x ∈ G.neighborFinset root) (hy : y ∈ secondLayer G root) : x ≠ y :=
      fun eq => Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root) hx (eq.symm ▸ hy)
    have auNe := separated nearA outerU
    have avNe := separated nearA outerV
    have buNe := separated nearB outerU
    have bvNe := separated nearB outerV
    have ruNe := noRoot u outerU
    have rvNe := noRoot v outerV
    have raNe := ra.ne
    have rbNe := rb.ne
    have uvNe := uv.ne
    let labels : Fin 5 → V := ![root, a, u, v, b]
    let pentagon : DirectedPentagon G := ⟨⟨labels, by
      intro i j eq
      fin_cases i <;> fin_cases j <;> simp [labels] at eq ⊢ <;> grind only⟩, by
      intro i
      fin_cases i
      · exact ra
      · exact au
      · exact uv
      · exact bv.symm
      · exact rb.symm⟩
    exact ⟨pentagon, rfl⟩

/-- A four-regular triangle-free and square-free graph without an eight-cycle has at least
thirty-four vertices. -/
theorem four_regular_no_eight_order_at_least_thirty_four [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 34 ≤ Fintype.card V := by
  classical
  by_contra notLarge
  have small : Fintype.card V ≤ 33 := by omega
  have lower := four_regular_no_eight_order_at_least_thirty_three G regular noSquare noTriangle noEight
  let equivalence := directedPentagonEdgeEquiv G noSquare noTriangle
  let : Fintype (DirectedPentagon G) := Fintype.ofEquiv _ equivalence.symm
  have pentagons : Fintype.card (DirectedPentagon G) = 12 * Fintype.card V := by
    rw [Fintype.card_congr equivalence, Fintype.card_sigma]
    simp only [Fintype.card_coe,
      ordered_internal_edges_eq_twelve_of_order_le_thirty_three G regular noSquare noTriangle noEight small]
    simp [Nat.mul_comm]
  have rotation := directed_pentagons_divisible_by_five G
  omega

/-- A four-regular graph of order at most thirty-three and girth at least five contains an eight-cycle. -/
theorem eight_cycle_for_order_le_thirty_three [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 33) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_thirty_four G regular noSquare noTriangle absent
  omega

/-- When each second layer has enough inner edges, the previous vertex of a pentagon fixes its
next vertex at the root. -/
private theorem pentagon_continuation_unique
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G)
    (many : ∀ root, 8 ≤ (edgesBetween G (secondLayer G root) (secondLayer G root)).card)
    {p q : DirectedPentagon G} (i : Fin 5)
    (root : p.1 i = q.1 i) (previous : p.1 (i + 4) = q.1 (i + 4)) : p.1 (i + 1) = q.1 (i + 1) := by
  have close : ∀ j : Fin 5, j + 4 + 1 = j := by decide
  have third : ∀ j : Fin 5, j + 2 + 1 = j + 3 := by decide
  have fourth : ∀ j : Fin 5, j + 3 + 1 = j + 4 := by decide
  have front : ∀ j : Fin 5, j + 1 + 1 = j + 2 := by decide
  have backwardNear (c : DirectedPentagon G) : c.1 (i + 4) ∈ G.neighborFinset (c.1 i) := by
    apply (G.mem_neighborFinset _ _).mpr
    exact (close i ▸ c.2 (i + 4)).symm
  have forwardNear (c : DirectedPentagon G) : c.1 (i + 1) ∈ G.neighborFinset (c.1 i) :=
    (G.mem_neighborFinset _ _).mpr (c.2 i)
  have touch (c : DirectedPentagon G) : branchesTouch G (c.1 i) (c.1 (i + 4)) (c.1 (i + 1)) := by
    have thirdDistinct : ∀ j : Fin 5, j + 3 ≠ j := by decide
    have secondDistinct : ∀ j : Fin 5, j + 2 ≠ j := by decide
    have back : c.1 (i + 3) ∈ branch G (c.1 i) (c.1 (i + 4)) := by
      have edge : G.Adj (c.1 (i + 3)) (c.1 (i + 4)) := fourth i ▸ c.2 (i + 3)
      exact Finset.mem_erase.mpr ⟨fun eq => thirdDistinct i (c.1.injective eq),
        (G.mem_neighborFinset _ _).mpr edge.symm⟩
    have next : c.1 (i + 2) ∈ branch G (c.1 i) (c.1 (i + 1)) :=
      Finset.mem_erase.mpr ⟨fun eq => secondDistinct i (c.1.injective eq),
        (G.mem_neighborFinset _ _).mpr (front i ▸ c.2 (i + 1))⟩
    have middle : G.Adj (c.1 (i + 2)) (c.1 (i + 3)) := third i ▸ c.2 (i + 2)
    exact ⟨c.1 (i + 3), back, c.1 (i + 2), next, middle.symm⟩
  have qNear : q.1 (i + 1) ∈ G.neighborFinset (p.1 i) := root.symm ▸ forwardNear q
  have qTouch : branchesTouch G (p.1 i) (p.1 (i + 4)) (q.1 (i + 1)) :=
    root.symm ▸ previous.symm ▸ touch q
  exact unique_branch_destination_of_eight_edges G regular noSquare noTriangle noEight (many (p.1 i))
    (backwardNear p) (forwardNear p) qNear (touch p) qTouch

/-- Some second layer has at most six ordered inner edges in a graph with the stated cycle
restrictions. Otherwise each directed pentagon would be determined by its first directed edge. -/
theorem exists_second_layer_with_at_most_six_edges [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) :
    ∃ root : V, (edgesBetween G (secondLayer G root) (secondLayer G root)).card ≤ 6 := by
  classical
  by_contra absent
  have many (root : V) : 8 ≤ (edgesBetween G (secondLayer G root) (secondLayer G root)).card := by
    have beyond : ¬ (edgesBetween G (secondLayer G root) (secondLayer G root)).card ≤ 6 :=
      fun h => absent ⟨root, h⟩
    have paired := ordered_edges_even G (secondLayer G root)
    omega
  let equivalence := directedPentagonEdgeEquiv G noSquare noTriangle
  let : Fintype (DirectedPentagon G) := Fintype.ofEquiv _ equivalence.symm
  let firstEdge (p : DirectedPentagon G) : Σ root : V, ↥(G.neighborFinset root) :=
    ⟨p.1 0, ⟨p.1 1, (G.mem_neighborFinset _ _).mpr (p.2 0)⟩⟩
  have injective : Function.Injective firstEdge := by
    intro p q equal
    have zero : p.1 0 = q.1 0 := congrArg Sigma.fst equal
    have one : p.1 1 = q.1 1 := congrArg (fun e => e.2.1) equal
    have two : p.1 2 = q.1 2 :=
      pentagon_continuation_unique G regular noSquare noTriangle noEight many 1 one zero
    have three : p.1 3 = q.1 3 :=
      pentagon_continuation_unique G regular noSquare noTriangle noEight many 2 two one
    have four : p.1 4 = q.1 4 :=
      pentagon_continuation_unique G regular noSquare noTriangle noEight many 3 three two
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact zero
    · exact one
    · exact two
    · exact three
    · exact four
  have upper : Fintype.card (DirectedPentagon G) ≤ 4 * Fintype.card V := by
    calc
      _ ≤ Fintype.card (Σ root : V, ↥(G.neighborFinset root)) := Fintype.card_le_of_injective firstEdge injective
      _ = _ := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_coe, G.card_neighborFinset_eq_degree, regular]
        simp [Nat.mul_comm]
  have lower : 8 * Fintype.card V ≤ Fintype.card (DirectedPentagon G) := by
    rw [Fintype.card_congr equivalence, Fintype.card_sigma]
    calc
      _ = ∑ _root : V, 8 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun root _ => by simpa only [Fintype.card_coe] using many root)
  have positive : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- A nonempty four-regular triangle-free and square-free graph without an eight-cycle has
at least thirty-eight vertices. -/
theorem four_regular_no_eight_order_at_least_thirty_eight [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 38 ≤ Fintype.card V := by
  obtain ⟨root, few⟩ := exists_second_layer_with_at_most_six_edges G regular noSquare noTriangle noEight
  have exterior := exterior_edges_le_outside_add_nine G regular noSquare noTriangle noEight root
  have count := outer_degree_count G regular noSquare noTriangle root
  have order := outside_card_add_seventeen G regular noSquare noTriangle root
  omega

/-- A nonempty four-regular graph of order at most thirty-seven and girth at least five
contains an eight-cycle. -/
theorem eight_cycle_for_order_le_thirty_seven [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 37) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_thirty_eight G regular noSquare noTriangle absent
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem five_cycle_of_directed_pentagon (p : DirectedPentagon G) : cycleGraph 5 ⊑ G := by
  refine ⟨⟨⟨p.1, ?_⟩, p.1.injective⟩⟩
  intro i j adj
  rcases (cycleGraph_adj (n := 3)).mp adj with forward | backward
  · have equal : i = j + 1 := sub_eq_iff_eq_add'.mp forward
    subst i
    exact (p.2 j).symm
  · have equal : j = i + 1 := sub_eq_iff_eq_add'.mp backward
    subst j
    exact p.2 i

/-- With no five-cycle, every second layer has no inner edges, giving a stronger bound
in the absence of an eight-cycle. -/
theorem four_regular_no_five_or_eight_order_at_least_forty_four [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noFive : ¬ cycleGraph 5 ⊑ G) (noEight : ¬ cycleGraph 8 ⊑ G) : 44 ≤ Fintype.card V := by
  obtain ⟨root⟩ := ‹Nonempty V›
  have noInner : (edgesBetween G (secondLayer G root) (secondLayer G root)).card = 0 := by
    by_contra nonzero
    obtain ⟨edge, present⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero nonzero)
    exact noFive (five_cycle_of_directed_pentagon G
      ((directedPentagonEdgeEquiv G noSquare noTriangle).symm ⟨root, ⟨edge, present⟩⟩))
  have exterior := exterior_edges_le_outside_add_nine G regular noSquare noTriangle noEight root
  have count := outer_degree_count G regular noSquare noTriangle root
  have order := outside_card_add_seventeen G regular noSquare noTriangle root
  omega

/-- A nonempty four-regular graph of order at most forty-three and girth at least six
contains an eight-cycle. -/
theorem eight_cycle_for_order_le_forty_three_of_no_five [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noFive : ¬ cycleGraph 5 ⊑ G) (small : Fintype.card V ≤ 43) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_five_or_eight_order_at_least_forty_four G regular noSquare noTriangle noFive absent
  omega

/-- The chosen leaves attached to one medium center lie in a single branch. -/
private theorem medium_star_leaves_in_one_branch
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (chosen other : ↥(mediumExterior G root) → V)
    (endpoints : ∀ p, chosen p ∈ outerNeighbors G root p.1 ∧ other p ∈ outerNeighbors G root p.1 ∧
      chosen p ≠ other p) (v : V)
    (nonempty : ((mediumExterior G root).attach.filter (fun p => other p = v)).Nonempty) :
    ∃ a ∈ G.neighborFinset root,
      (((mediumExterior G root).attach.filter (fun p => other p = v)).image chosen) ⊆ branch G root a := by
  classical
  let incident := (mediumExterior G root).attach.filter (fun p => other p = v)
  obtain ⟨p, hp⟩ := nonempty
  have pOuter := (mem_outerNeighbors_iff G).mp (endpoints p).1
  obtain ⟨a, ha, pa⟩ := Finset.mem_biUnion.mp pOuter.2
  have nearA := (G.mem_neighborFinset _ _).mp ha
  refine ⟨a, ha, ?_⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  by_cases same : p = q
  · exact same ▸ pa
  obtain ⟨b, hb, qb⟩ := Finset.mem_biUnion.mp ((mem_outerNeighbors_iff G).mp (endpoints q).1).2
  by_cases equal : a = b
  · exact equal.symm ▸ qb
  have pAtV : other p = v := (Finset.mem_filter.mp hp).2
  have qAtV : other q = v := (Finset.mem_filter.mp hq).2
  have pOut : p.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp p.2).1
  have qOut : q.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp q.2).1
  exact (noEight (eight_cycle_of_exterior_path G noSquare noTriangle pOut qOut (fun e => same (Subtype.ext e))
    (endpoints p).1 (pAtV ▸ (endpoints p).2.1) (qAtV ▸ (endpoints q).2.1) (endpoints q).1
    (pAtV ▸ (endpoints p).2.2) (qAtV ▸ (endpoints q).2.2)
    nearA ((G.mem_neighborFinset _ _).mp hb) equal pa qb)).elim

/-- If one leaf is the other endpoint for three medium vertices, their chosen leaves occupy
one complete branch. -/
private theorem full_medium_star_covers_branch
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (chosen other : ↥(mediumExterior G root) → V) (chosenInjective : Function.Injective chosen)
    (endpoints : ∀ p, chosen p ∈ outerNeighbors G root p.1 ∧ other p ∈ outerNeighbors G root p.1 ∧
      chosen p ≠ other p) (v : V)
    (full : ((mediumExterior G root).attach.filter (fun p => other p = v)).card = 3) :
    ∃ a ∈ G.neighborFinset root,
      (((mediumExterior G root).attach.filter (fun p => other p = v)).image chosen) = branch G root a := by
  classical
  obtain ⟨a, ha, subset⟩ := medium_star_leaves_in_one_branch G noSquare noTriangle noEight chosen other endpoints v
    (Finset.card_pos.mp (by omega))
  refine ⟨a, ha, Finset.eq_of_subset_of_card_le subset ?_⟩
  rw [Finset.card_image_of_injective _ chosenInjective, full, card_branch G regular ((G.mem_neighborFinset _ _).mp ha)]

/-- At a sparse root of an order-thirty-eight counterexample, nine exterior vertices each
have two second-layer neighbors and every other exterior vertex has exactly one. -/
private theorem order_thirty_eight_sparse_root_counts
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (small : Fintype.card V ≤ 38) {root : V}
    (few : (edgesBetween G (secondLayer G root) (secondLayer G root)).card ≤ 6) :
    (edgesBetween G (secondLayer G root) (secondLayer G root)).card = 6 ∧
    (highExterior G root).card = 0 ∧ (mediumExterior G root).card = 9 ∧
    (singleExterior G root).card = 12 := by
  classical
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let high := highExterior G root
  let two := mediumExterior G root
  let one := singleExterior G root
  let marked := markedOuter G root
  let unmarked := unmarkedOuter G root
  obtain ⟨population, highIncidence, covers, totalEdges⟩ := exterior_counts G noSquare noTriangle noEight root
  change high.card + two.card + one.card ≤ outside.card at population
  change (∑ y ∈ high, (outerNeighbors G root y).card) = marked.card at highIncidence
  change (edgesBetween G outer outside).card = marked.card + 2 * two.card + one.card at totalEdges
  have highUpper : marked.card ≤ 4 * high.card := by
    rw [← highIncidence]
    calc
      _ ≤ ∑ _p ∈ high, 4 := Finset.sum_le_sum (fun y _ => outerNeighbors_card_le_four G regular root y)
      _ = _ := by simp [Nat.mul_comm]
  have unmarkedCount : unmarked.card + marked.card = 12 := card_unmarked_add_marked G regular noSquare root
  have capacity : 4 * two.card ≤ 3 * unmarked.card :=
    medium_exterior_capacity G noSquare noTriangle noEight (root := root) unmarked 3 (by
      intro x hx
      exact outer_vertex_has_at_most_three_exterior_neighbors G regular (Finset.mem_sdiff.mp hx).1) covers
  have order : outside.card + 17 = Fintype.card V := outside_card_add_seventeen G regular noSquare noTriangle root
  have demand : 48 ≤ 12 + (edgesBetween G outer outer).card + (edgesBetween G outer outside).card :=
    outer_degree_count G regular noSquare noTriangle root
  change (edgesBetween G outer outer).card ≤ 6 at few
  have exacts : outside.card = 21 ∧ (edgesBetween G outer outer).card = 6 ∧
      high.card + two.card + one.card = 21 ∧ marked.card = 4 * high.card ∧
      4 * two.card + 3 * marked.card = 36 := by omega
  obtain ⟨outsideCard, innerCard, allCount, highExact, starExact⟩ := exacts
  have highBound : high.card ≤ 1 := high_exterior_card_le_one G regular noSquare noTriangle noEight root
  by_cases h : high.card = 0
  · change (edgesBetween G outer outer).card = 6 ∧ high.card = 0 ∧ two.card = 9 ∧ one.card = 12
    exact ⟨innerCard, h, by omega, by omega⟩
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    have pOut : p ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp hp).1
    have full : (outerNeighbors G root p).card = 4 :=
      high_exterior_four_of_saturation G regular highIncidence highExact hp
    have noTwo : two.card = 0 := medium_exterior_card_eq_zero_of_four G regular noSquare noTriangle noEight pOut full
    omega

private theorem ordered_edges_of_three_vertices_le_four
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (s : Finset V) (small : s.card ≤ 3) : (edgesBetween G s s).card ≤ 4 := by
  classical
  let neighbors (x : V) := G.neighborFinset x ∩ s
  have member {x y : V} : y ∈ neighbors x ↔ G.Adj x y ∧ y ∈ s := by simp [neighbors, G.mem_neighborFinset]
  have even := ordered_edges_even G s
  rw [card_edgesBetween] at even ⊢
  change 2 ∣ ∑ x ∈ s, (neighbors x).card at even
  change ∑ x ∈ s, (neighbors x).card ≤ 4
  by_contra many
  have eachSmall (x : V) (hx : x ∈ s) : (neighbors x).card ≤ 2 := by
    have subset : neighbors x ⊆ s.erase x := fun y hy =>
      Finset.mem_erase.mpr ⟨(member.mp hy).1.ne.symm, (member.mp hy).2⟩
    have le := Finset.card_le_card subset
    rw [Finset.card_erase_of_mem hx] at le
    omega
  have sumBound : (∑ x ∈ s, (neighbors x).card) ≤ 2 * s.card := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum eachSmall
  have full : s.card = 3 := by omega
  have eachTwo (x : V) (hx : x ∈ s) : (neighbors x).card = 2 := by
    by_contra unequal
    have strict := Finset.sum_lt_sum eachSmall ⟨x, hx, lt_of_le_of_ne (eachSmall x hx) unequal⟩
    simp only [Finset.sum_const, nsmul_eq_mul, full] at strict
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨b, c, bc, pair⟩ := Finset.card_eq_two.mp (eachTwo a ha)
  obtain ⟨ab, hb⟩ := member.mp (pair.symm ▸ (Finset.mem_insert_self b {c}))
  obtain ⟨ac, hc⟩ := member.mp (pair.symm ▸ (by simp : c ∈ ({b, c} : Finset V)))
  have all : ({a, b, c} : Finset V) = s := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, ha, hb, hc]
    · simp [Finset.card_insert_of_notMem, full, ab.ne, ac.ne, bc]
  obtain ⟨d, hd, da⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset V).card < (neighbors b).card by simp [eachTwo b hb])
  obtain ⟨bd, ds⟩ := member.mp hd
  have dc : d = c := by
    have present : d ∈ ({a, b, c} : Finset V) := all.symm ▸ ds
    have h : d = a ∨ d = b ∨ d = c := by simpa using present
    rcases h with eq | eq | eq
    · exact (da (Finset.mem_singleton.mpr eq)).elim
    · exact (bd.ne eq.symm).elim
    · exact eq
  exact noTriangle a b c ab (dc ▸ bd) ac.symm

/-- Two inner edges between the leaves of two branches make an eight-cycle if one branch's
leaves are also attached by medium vertices to a common exterior-star center. -/
private theorem eight_cycle_of_parallel_inner_and_medium_star
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b center u u' v v' p q : V}
    (ha : G.Adj root a) (hb : G.Adj root b) (ab : a ≠ b)
    (uA : u ∈ branch G root a) (u'A : u' ∈ branch G root a)
    (vB : v ∈ branch G root b) (v'B : v' ∈ branch G root b)
    (centerOuter : center ∈ secondLayer G root)
    (centerAway : center ≠ u ∧ center ≠ u' ∧ center ≠ v ∧ center ≠ v')
    (uDifferent : u ≠ u') (vDifferent : v ≠ v')
    (pOut : p ∈ outsideRadiusTwo G root) (qOut : q ∈ outsideRadiusTwo G root) (pq : p ≠ q)
    (pu : G.Adj p u) (pc : G.Adj p center) (qu' : G.Adj q u') (qc : G.Adj q center)
    (uv : G.Adj u v) (u'v' : G.Adj u' v') : cycleGraph 8 ⊑ G := by
  have asOuter {x t : V} (near : G.Adj root t) (hx : x ∈ branch G root t) : x ∈ secondLayer G root :=
    Finset.mem_biUnion.mpr ⟨t, (G.mem_neighborFinset _ _).mpr near, hx⟩
  have bOff {x : V} (hx : x ∈ secondLayer G root) : b ≠ x := fun eq =>
    Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr hb) (eq.symm ▸ hx)
  have uOuter := asOuter ha uA
  have u'Outer := asOuter ha u'A
  have vOuter := asOuter hb vB
  have v'Outer := asOuter hb v'B
  have bAway : b ≠ u ∧ b ≠ u' ∧ b ≠ v ∧ b ≠ v' ∧ b ≠ center :=
    ⟨bOff uOuter, bOff u'Outer, bOff vOuter, bOff v'Outer, bOff centerOuter⟩
  have outAway {x : V} (hx : x ∈ outsideRadiusTwo G root) :
      x ≠ b ∧ x ≠ u ∧ x ≠ u' ∧ x ≠ v ∧ x ≠ v' ∧ x ≠ center := by
    have info := (mem_outsideRadiusTwo_iff G).mp hx
    have far {y : V} (hy : y ∈ secondLayer G root) : x ≠ y := fun eq => info.2.2 (eq.symm ▸ hy)
    exact ⟨fun eq => info.2.1 (eq.symm ▸ hb), far uOuter, far u'Outer, far vOuter, far v'Outer, far centerOuter⟩
  have pAway := outAway pOut
  have qAway := outAway qOut
  have pairAway {x y : V} (hx : x ∈ branch G root a) (hy : y ∈ branch G root b) : x ≠ y :=
    branch_vertex_ne_of_near G noSquare ha hb ab hx hy
  have cross : u ≠ v ∧ u ≠ v' ∧ u' ≠ v ∧ u' ≠ v' := ⟨pairAway uA vB, pairAway uA v'B, pairAway u'A vB, pairAway u'A v'B⟩
  let labels : Fin 8 → V := ![u, p, center, q, u', v', b, v]
  apply eight_cycle_of_labels G labels
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp [labels] at eq ⊢ <;> grind only
  · intro i
    fin_cases i
    · exact pu.symm
    · exact pc
    · exact qc.symm
    · exact qu'
    · exact u'v'
    · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase v'B)).symm
    · exact (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase vB)
    · exact uv.symm

/-- In the remaining order-thirty-eight configuration, active leaves from a single full star
would force an eight-cycle, so there are at most three vertices supporting the inner edges. -/
private theorem three_medium_stars_prevent_six_inner_edges
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (highEmpty : (highExterior G root).card = 0) (mediumCard : (mediumExterior G root).card = 9)
    (inner : (edgesBetween G (secondLayer G root) (secondLayer G root)).card = 6) : False := by
  classical
  let outer := secondLayer G root
  let two := mediumExterior G root
  have outerCard : outer.card = 12 := card_secondLayer G regular noSquare root
  have noMarked : unmarkedOuter G root = outer := by
    simp [unmarkedOuter, markedOuter, Finset.card_eq_zero.mp highEmpty, outer]
  have covers : ∀ p ∈ two, outerNeighbors G root p ⊆ outer := by
    simpa only [noMarked] using (exterior_counts G noSquare noTriangle noEight root).2.2.1
  have cap := medium_exterior_capacity_with_equality G noSquare noTriangle noEight (root := root) outer 3 (by
    intro x hx
    exact outer_vertex_has_at_most_three_exterior_neighbors G regular hx) covers
  have exactCap : (3 + 1) * (mediumExterior G root).card = 3 * outer.card := by rw [mediumCard, outerCard]
  obtain ⟨centers, chosen, other, centersOuter, centersCount, chosenInjective, endpoints, stars⟩ := cap.2 exactCap
  have three : centers.card = 3 := by omega
  let assigned := two.attach.image chosen
  have assignedCard : assigned.card = 9 := by
    change (two.attach.image chosen).card = 9
    rw [Finset.card_image_of_injective _ chosenInjective, Finset.card_attach, show two.card = 9 from mediumCard]
  have assignedCover : assigned = outer \ centers := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨covers t.1 t.2 (endpoints t).1, (endpoints t).2.2.2⟩
    · have count := Finset.card_sdiff_add_card_eq_card centersOuter
      omega
  have endpoints' (p : ↥two) : chosen p ∈ outerNeighbors G root p.1 ∧ other p ∈ outerNeighbors G root p.1 ∧
      chosen p ≠ other p :=
    ⟨(endpoints p).1, (endpoints p).2.1, fun eq => (endpoints p).2.2.2 (eq.symm ▸ (endpoints p).2.2.1)⟩
  let active := outer.filter (fun x => ∃ y ∈ outer, G.Adj x y)
  have offCenters {x y : V} (hx : x ∈ outer) (hy : y ∈ outer) (xy : G.Adj x y) : x ∉ centers := by
    intro center
    have atLeast := (stars x center).2
    have atMost := outer_vertex_has_at_most_two_exterior_neighbors G regular noTriangle hx hy xy
    omega
  have activeAttachment (x : ↥active) : ∃ p : ↥two, chosen p = x.1 := by
    obtain ⟨xOut, y, yOut, xy⟩ := Finset.mem_filter.mp x.2
    have there : x.1 ∈ assigned := assignedCover.symm ▸ Finset.mem_sdiff.mpr ⟨xOut, offCenters xOut yOut xy⟩
    obtain ⟨t, _, eq⟩ := Finset.mem_image.mp there
    exact ⟨t, eq⟩
  let attachment (x : ↥active) := Classical.choose (activeAttachment x)
  have chosenEq (x : ↥active) : chosen (attachment x) = x.1 := Classical.choose_spec (activeAttachment x)
  let toCenter (x : ↥active) : ↥centers := ⟨other (attachment x), (endpoints (attachment x)).2.2.1⟩
  have centersInj : Function.Injective toCenter := by
    intro x y equal
    by_contra different
    have xyNe : x.1 ≠ y.1 := fun eq => different (Subtype.ext eq)
    let u := attachment x
    let v := attachment y
    let center := (toCenter x).1
    have centerU : other u = center := rfl
    have centerV : other v = center := (congrArg Subtype.val equal).symm
    have centerIn := (toCenter x).2
    have uIn : chosen u = x.1 := chosenEq x
    have vIn : chosen v = y.1 := chosenEq y
    have uvNe : u.1 ≠ v.1 := fun eq => xyNe (uIn.symm.trans ((congrArg chosen (Subtype.ext eq)).trans vIn))
    obtain ⟨a, ha, whole⟩ := full_medium_star_covers_branch G regular noSquare noTriangle noEight
      chosen other chosenInjective endpoints' center (stars center centerIn).1
    have na := (G.mem_neighborFinset _ _).mp ha
    have xIn : x.1 ∈ branch G root a := whole ▸ Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, centerU⟩, uIn⟩
    have yIn : y.1 ∈ branch G root a := whole ▸ Finset.mem_image.mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, centerV⟩, vIn⟩
    obtain ⟨xOut, w, wOut, xw⟩ := Finset.mem_filter.mp x.2
    obtain ⟨yOut, z, zOut, yz⟩ := Finset.mem_filter.mp y.2
    obtain ⟨b, hb, wb⟩ := Finset.mem_biUnion.mp wOut
    obtain ⟨c, hc, zc⟩ := Finset.mem_biUnion.mp zOut
    have avoid {p t : V} (near : G.Adj root p) (ht : t ∈ outer) : t ≠ p := fun eq =>
      Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
        ((G.mem_neighborFinset _ _).mpr near) (eq ▸ ht)
    have arm {p t : V} (ht : t ∈ branch G root p) : G.Adj p t :=
      (G.mem_neighborFinset _ _).mp (Finset.mem_of_mem_erase ht)
    have ab : a ≠ b := fun eq => noTriangle a x.1 w (arm xIn) xw ((eq.symm ▸ arm wb : G.Adj a w)).symm
    have ac : a ≠ c := fun eq => noTriangle a y.1 z (arm yIn) yz ((eq.symm ▸ arm zc : G.Adj a z)).symm
    have nb := (G.mem_neighborFinset _ _).mp hb
    have nc := (G.mem_neighborFinset _ _).mp hc
    by_cases bc : b = c
    · subst c
      have wz : w ≠ z := fun eq => xyNe (neighbor_in_branch_unique G noSquare (avoid na wOut)
        xIn yIn xw.symm (eq.symm ▸ yz.symm))
      have centerAway : center ≠ x.1 ∧ center ≠ y.1 ∧ center ≠ w ∧ center ≠ z :=
        ⟨fun eq => offCenters xOut wOut xw (eq ▸ centerIn),
          fun eq => offCenters yOut zOut yz (eq ▸ centerIn),
          fun eq => offCenters wOut xOut xw.symm (eq ▸ centerIn),
          fun eq => offCenters zOut yOut yz.symm (eq ▸ centerIn)⟩
      have su : u.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp u.2).1
      have sv : v.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp v.2).1
      have uAdj : G.Adj u.1 center := centerU ▸ ((mem_outerNeighbors_iff G).mp (endpoints u).2.1).1
      have vAdj : G.Adj v.1 center := centerV ▸ ((mem_outerNeighbors_iff G).mp (endpoints v).2.1).1
      exact noEight (eight_cycle_of_parallel_inner_and_medium_star G noSquare noTriangle na nb ab
        xIn yIn wb zc (centersOuter centerIn) centerAway xyNe wz su sv uvNe
        (uIn ▸ ((mem_outerNeighbors_iff G).mp (endpoints u).1).1)
        uAdj (vIn ▸ ((mem_outerNeighbors_iff G).mp (endpoints v).1).1) vAdj xw yz)
    · exact noEight (eight_cycle_of_split_branch G noSquare noTriangle nb na nc ab.symm bc ac
        wb xIn yIn zc xyNe xw.symm yz)
  have activeSmall : active.card ≤ 3 := by
    simpa only [Fintype.card_coe, three] using Fintype.card_le_of_injective toCenter centersInj
  have edgeSubset : edgesBetween G outer outer ⊆ edgesBetween G active active := by
    intro e he
    obtain ⟨both, adj⟩ := Finset.mem_filter.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp both
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hx, e.2, hy, adj⟩, Finset.mem_filter.mpr ⟨hy, e.1, hx, adj.symm⟩⟩, adj⟩
  have bound := (Finset.card_le_card edgeSubset).trans
    (ordered_edges_of_three_vertices_le_four G noTriangle active activeSmall)
  change (edgesBetween G outer outer).card = 6 at inner
  omega

/-- A four-regular triangle-free and square-free graph without an eight-cycle has at least
thirty-nine vertices. -/
theorem four_regular_no_eight_order_at_least_thirty_nine [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 39 ≤ Fintype.card V := by
  by_contra beyond
  have small : Fintype.card V ≤ 38 := by omega
  obtain ⟨root, few⟩ := exists_second_layer_with_at_most_six_edges G regular noSquare noTriangle noEight
  obtain ⟨inner, high, two, _⟩ := order_thirty_eight_sparse_root_counts G regular noSquare noTriangle noEight small few
  exact three_medium_stars_prevent_six_inner_edges G regular noSquare noTriangle noEight high two inner

/-- A nonempty four-regular graph of order at most thirty-eight and girth at least five
contains an eight-cycle. -/
theorem eight_cycle_for_order_le_thirty_eight [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 38) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_at_least_thirty_nine G regular noSquare noTriangle absent
  omega

/-- If a high exterior vertex sees exactly three branches, every medium exterior vertex
has a neighbor in the branch it misses. -/
theorem medium_vertices_all_meet_missing_branch
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p : V} (pOut : p ∈ outsideRadiusTwo G root)
    (pRate : (outerNeighbors G root p).card = 3) :
    ∃ a ∈ G.neighborFinset root, a ∉ branchesSeenBy G root p ∧
      ∀ q ∈ mediumExterior G root, a ∈ branchesSeenBy G root q := by
  classical
  let near := G.neighborFinset root
  let seen := branchesSeenBy G root p
  have nearCard : near.card = 4 := by rw [show near = G.neighborFinset root from rfl, G.card_neighborFinset_eq_degree, regular]
  have seenCard : seen.card = 3 := (card_branches_seen_by_exterior G noSquare pOut).trans pRate
  have seenSubset : seen ⊆ near := Finset.filter_subset _ _
  have gapCard : (near \ seen).card = 1 := by
    have balance := Finset.card_sdiff_add_card_eq_card seenSubset
    omega
  obtain ⟨a, missing⟩ := Finset.card_pos.mp (show 0 < (near \ seen).card by omega)
  obtain ⟨ha, notSeen⟩ := Finset.mem_sdiff.mp missing
  refine ⟨a, ha, notSeen, ?_⟩
  intro q hq
  obtain ⟨qOut, qRate⟩ := Finset.mem_filter.mp hq
  let qSeen := branchesSeenBy G root q
  have qCard : qSeen.card = 2 := (card_branches_seen_by_exterior G noSquare qOut).trans qRate
  have qSubset : qSeen ⊆ near := Finset.filter_subset _ _
  have pHigh : 3 ≤ (outerNeighbors G root p).card := le_of_eq pRate.symm
  have pq : p ≠ q := fun eq => by rw [eq] at pRate; omega
  have meet := common_branches_seen_by_exterior_at_most_one G noSquare noTriangle noEight pOut qOut pq pHigh (le_of_eq qRate.symm)
  by_contra qMisses
  have subset : qSeen ⊆ seen := by
    intro b hb
    by_contra pMisses
    have bGap : b ∈ near \ seen := Finset.mem_sdiff.mpr ⟨qSubset hb, pMisses⟩
    have equal := Finset.card_le_one.mp (le_of_eq gapCard) b bGap a missing
    exact qMisses (equal ▸ hb)
  change (seen ∩ qSeen).card ≤ 1 at meet
  rw [Finset.inter_eq_right.mpr subset, qCard] at meet
  omega

/-- At a sparse root of an order-thirty-nine counterexample, this lists the only two
possible exterior profiles. The entries count high vertices, marked leaves, medium vertices,
and singleton vertices, in that order. -/
theorem order_thirty_nine_sparse_root_exterior_profiles
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (size : Fintype.card V = 39) {root : V}
    (few : (edgesBetween G (secondLayer G root) (secondLayer G root)).card ≤ 6) :
    ((highExterior G root).card, (markedOuter G root).card, (mediumExterior G root).card,
      (singleExterior G root).card) ∈ ({(0, 0, 8, 14), (1, 3, 6, 15)} : Finset (ℕ × ℕ × ℕ × ℕ)) := by
  classical
  let outer := secondLayer G root
  let outside := outsideRadiusTwo G root
  let high := highExterior G root
  let two := mediumExterior G root
  let one := singleExterior G root
  let marked := markedOuter G root
  let unmarked := unmarkedOuter G root
  have order : outside.card + 17 = Fintype.card V := outside_card_add_seventeen G regular noSquare noTriangle root
  have outsideCard : outside.card = 22 := by omega
  have cut : 48 = 12 + (edgesBetween G outer outer).card + (edgesBetween G outer outside).card :=
    outer_degree_count_exact G regular noSquare noTriangle root
  have exteriorUpper : (edgesBetween G outer outside).card ≤ outside.card + 9 :=
    exterior_edges_le_outside_add_nine G regular noSquare noTriangle noEight root
  have paired : 2 ∣ (edgesBetween G outer outer).card := ordered_edges_even G outer
  change (edgesBetween G outer outer).card ≤ 6 at few
  have inner : (edgesBetween G outer outer).card = 6 := by omega
  have exterior : (edgesBetween G outer outside).card = 30 := by omega
  obtain ⟨population, highIncidence, covers, totalEdges⟩ := exterior_counts G noSquare noTriangle noEight root
  change high.card + two.card + one.card ≤ outside.card at population
  change (∑ y ∈ high, (outerNeighbors G root y).card) = marked.card at highIncidence
  change (edgesBetween G outer outside).card = marked.card + 2 * two.card + one.card at totalEdges
  have unmarkedCount : unmarked.card + marked.card = 12 := card_unmarked_add_marked G regular noSquare root
  have capacity : 4 * two.card ≤ 3 * unmarked.card :=
    medium_exterior_capacity G noSquare noTriangle noEight (root := root) unmarked 3 (by
      intro x hx
      exact outer_vertex_has_at_most_three_exterior_neighbors G regular (Finset.mem_sdiff.mp hx).1) covers
  have highBound : high.card ≤ 1 := high_exterior_card_le_one G regular noSquare noTriangle noEight root
  change (high.card, marked.card, two.card, one.card) ∈ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  by_cases absent : high.card = 0
  · have noMarked : marked.card = 0 := by
      rw [Finset.card_eq_zero.mp absent, Finset.sum_empty] at highIncidence
      exact highIncidence.symm
    have notNine : two.card ≠ 9 :=
      fun nine => three_medium_stars_prevent_six_inner_edges G regular noSquare noTriangle noEight absent nine inner
    omega
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero absent)
    have singleton : high = {p} := (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hp) (by simpa using highBound)).symm
    obtain ⟨pOut, pRate⟩ := Finset.mem_filter.mp hp
    have markRate : marked.card = (outerNeighbors G root p).card := by
      rw [singleton, Finset.sum_singleton] at highIncidence
      exact highIncidence.symm
    have notFour : (outerNeighbors G root p).card ≠ 4 := by
      intro full
      have absentTwo : two.card = 0 := medium_exterior_card_eq_zero_of_four G regular noSquare noTriangle noEight pOut full
      omega
    have upper := outerNeighbors_card_le_four G regular root p
    omega

def MediumExteriorPartition.fiber {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) (v : V) : Finset ↥(mediumExterior G root) :=
  (mediumExterior G root).attach.filter (fun q => star.other q = v)

private theorem MediumExteriorPartition.chosen_ne_other {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) (v : ↥(mediumExterior G root)) : star.chosen v ≠ star.other v :=
  fun equal => (star.incidences v).2.2.2 (equal.symm ▸ (star.incidences v).2.2.1)

private theorem MediumExteriorPartition.outer_neighbors_eq {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) (v : ↥(mediumExterior G root)) :
    outerNeighbors G root v.1 = {star.chosen v, star.other v} := by
  have cardV : (outerNeighbors G root v.1).card = 2 := (Finset.mem_filter.mp v.2).2
  have cardPair : ({star.chosen v, star.other v} : Finset V).card = 2 := by simp [star.chosen_ne_other G v]
  have subset : ({star.chosen v, star.other v} : Finset V) ⊆ outerNeighbors G root v.1 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with equal | rest
    · exact equal.symm ▸ (star.incidences v).1
    · exact (Finset.mem_singleton.mp rest).symm ▸ (star.incidences v).2.1
  exact (Finset.eq_of_subset_of_card_le subset (by omega)).symm

private theorem MediumExteriorPartition.repeated_branch_pair_makes_eight
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) {p q : ↥(mediumExterior G root)} {a b : V}
    (ha : G.Adj root a) (hb : G.Adj root b) (different : a ≠ b)
    (centersDistinct : star.other p ≠ star.other q)
    (pA : star.chosen p ∈ branch G root a) (pB : star.other p ∈ branch G root b)
    (qBranches : (star.chosen q ∈ branch G root a ∧ star.other q ∈ branch G root b) ∨
      (star.other q ∈ branch G root a ∧ star.chosen q ∈ branch G root b)) : cycleGraph 8 ⊑ G := by
  have positions : p ≠ q := fun eq => centersDistinct (congrArg star.other eq)
  have exterior (t : ↥(mediumExterior G root)) : t.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp t.2).1
  have chooseAdj (t : ↥(mediumExterior G root)) : G.Adj t.1 (star.chosen t) :=
    ((mem_outerNeighbors_iff G).mp (star.incidences t).1).1
  have centerAdj (t : ↥(mediumExterior G root)) : G.Adj t.1 (star.other t) :=
    ((mem_outerNeighbors_iff G).mp (star.incidences t).2.1).1
  have disjoint (s t : ↥(mediumExterior G root)) : star.chosen s ≠ star.other t :=
    fun eq => (star.incidences s).2.2.2 (eq.symm ▸ (star.incidences t).2.2.1)
  rcases qBranches with ⟨qA, qB⟩ | ⟨qA, qB⟩
  · exact eight_cycle_of_parallel_exterior_pairs G noSquare noTriangle ha hb different pA qA qB pB
      (fun eq => positions (star.chosen_injective eq)) centersDistinct.symm (exterior p) (exterior q)
      (fun eq => positions (Subtype.ext eq)) (chooseAdj p) (centerAdj p) (centerAdj q) (chooseAdj q)
  · exact eight_cycle_of_parallel_exterior_pairs G noSquare noTriangle ha hb different pA qA qB pB
      (disjoint p q) (disjoint q p) (exterior p) (exterior q) (fun eq => positions (Subtype.ext eq))
      (chooseAdj p) (centerAdj p) (chooseAdj q) (centerAdj q)

/-- The two branch indices of each star. A nonempty star uses two different branches,
and different nonempty stars use different unordered pairs of branches. -/
structure MediumStarLayout {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) where
  source : ↥star.centers → ↥(G.neighborFinset root)
  target : ↥star.centers → ↥(G.neighborFinset root)
  source_mem : ∀ c, c.1 ∈ branch G root (source c).1
  target_mem : ∀ c, ((star.fiber G c.1).image star.chosen) ⊆ branch G root (target c).1
  target_ne_source : ∀ c, (star.fiber G c.1).Nonempty → target c ≠ source c
  no_repeated_pair : ∀ c d, (star.fiber G c.1).Nonempty → (star.fiber G d.1).Nonempty →
    ((source c = source d ∧ target c = target d) ∨ (source c = target d ∧ target c = source d)) → c = d

private theorem medium_star_layout
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves) (outsideCenters : star.centers ⊆ secondLayer G root) :
    Nonempty (MediumStarLayout G star) := by
  classical
  let near := G.neighborFinset root
  have sourceExists (c : ↥star.centers) : ∃ a ∈ near, c.1 ∈ branch G root a :=
    Finset.mem_biUnion.mp (outsideCenters c.2)
  let source (c : ↥star.centers) : ↥near :=
    ⟨Classical.choose (sourceExists c), (Classical.choose_spec (sourceExists c)).1⟩
  have sourceMem (c : ↥star.centers) : c.1 ∈ branch G root (source c).1 :=
    (Classical.choose_spec (sourceExists c)).2
  have targetExists (c : ↥star.centers) : ∃ a ∈ near,
      ((star.fiber G c.1).image star.chosen) ⊆ branch G root a := by
    by_cases active : (star.fiber G c.1).Nonempty
    · exact medium_star_leaves_in_one_branch G noSquare noTriangle noEight star.chosen star.other
        (fun p => ⟨(star.incidences p).1, (star.incidences p).2.1, star.chosen_ne_other G p⟩) c.1 active
    · exact ⟨source c, (source c).2, by simp [Finset.not_nonempty_iff_eq_empty.mp active]⟩
  let target (c : ↥star.centers) : ↥near :=
    ⟨Classical.choose (targetExists c), (Classical.choose_spec (targetExists c)).1⟩
  have targetMem (c : ↥star.centers) : ((star.fiber G c.1).image star.chosen) ⊆ branch G root (target c).1 :=
    (Classical.choose_spec (targetExists c)).2
  have armOf (c : ↥star.centers) {p : ↥(mediumExterior G root)} (hp : p ∈ star.fiber G c.1) :
      star.other p ∈ branch G root (source c).1 :=
    ((Finset.mem_filter.mp hp).2).symm ▸ sourceMem c
  have targetDifferent (c : ↥star.centers) (active : (star.fiber G c.1).Nonempty) : target c ≠ source c := by
    intro same
    obtain ⟨p, hp⟩ := active
    have seen : star.chosen p ∈ branch G root (source c).1 :=
      congrArg Subtype.val same ▸ targetMem c (Finset.mem_image_of_mem star.chosen hp)
    have exterior : p.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp p.2).1
    have nearSource := (G.mem_neighborFinset _ _).mp (source c).2
    exact star.chosen_ne_other G p (neighbor_in_branch_unique G noSquare
      (outside_ne_branch_parent G exterior nearSource) seen (armOf c hp)
      ((mem_outerNeighbors_iff G).mp (star.incidences p).1).1
      ((mem_outerNeighbors_iff G).mp (star.incidences p).2.1).1)
  refine ⟨⟨source, target, sourceMem, targetMem, targetDifferent, ?_⟩⟩
  intro c d cActive dActive pairs
  by_contra distinct
  obtain ⟨p, hp⟩ := cActive
  obtain ⟨q, hq⟩ := dActive
  have pC : star.other p = c.1 := (Finset.mem_filter.mp hp).2
  have qD : star.other q = d.1 := (Finset.mem_filter.mp hq).2
  have centerDistinct : star.other p ≠ star.other q := fun eq => distinct
    (Subtype.ext (pC.symm.trans (eq.trans qD)))
  have sourceNear := (G.mem_neighborFinset _ _).mp (source c).2
  have targetNear := (G.mem_neighborFinset _ _).mp (target c).2
  have ne : (target c).1 ≠ (source c).1 := fun eq => targetDifferent c ⟨p, hp⟩ (Subtype.ext eq)
  have pChosen := targetMem c (Finset.mem_image_of_mem star.chosen hp)
  have qChosen := targetMem d (Finset.mem_image_of_mem star.chosen hq)
  have qOther := armOf d hq
  apply noEight (star.repeated_branch_pair_makes_eight G noSquare noTriangle targetNear sourceNear ne centerDistinct
    pChosen (armOf c hp) ?_)
  rcases pairs with ⟨sameSources, sameTargets⟩ | ⟨sourceTarget, targetSource⟩
  · exact Or.inl ⟨congrArg Subtype.val sameTargets.symm ▸ qChosen,
      congrArg Subtype.val sameSources.symm ▸ qOther⟩
  · exact Or.inr ⟨congrArg Subtype.val targetSource.symm ▸ qOther,
      congrArg Subtype.val sourceTarget.symm ▸ qChosen⟩

/-- When a three-neighbor exterior vertex coexists with six medium vertices, the latter
are arranged in three two-leaf stars centered in the missing branch. -/
theorem six_medium_vertices_form_three_stars
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root p : V} (pOut : p ∈ outsideRadiusTwo G root)
    (pRate : (outerNeighbors G root p).card = 3) (mediumCard : (mediumExterior G root).card = 6) :
    ∃ a ∈ G.neighborFinset root, a ∉ branchesSeenBy G root p ∧
      ∃ star : MediumExteriorPartition G root (unmarkedOuter G root),
        star.centers = branch G root a ∧
        ∀ v ∈ star.centers, (star.fiber G v).card = 2 ∧
          ∃ b ∈ G.neighborFinset root, b ≠ a ∧
            ((star.fiber G v).image star.chosen) = branch G root b \ markedOuter G root := by
  classical
  let two := mediumExterior G root
  obtain ⟨a, ha, missing, allMeet⟩ := medium_vertices_all_meet_missing_branch G regular noSquare noTriangle noEight pOut pRate
  let arm := branch G root a
  have armCard : arm.card = 3 := card_branch G regular ((G.mem_neighborFinset _ _).mp ha)
  let seen := branchesSeenBy G root p
  have seenCard : seen.card = 3 := (card_branches_seen_by_exterior G noSquare pOut).trans pRate
  have seenExact : seen = (G.neighborFinset root).erase a := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact Finset.mem_erase.mpr ⟨fun same => missing (same ▸ hb), (Finset.mem_filter.mp hb).1⟩
    · rw [Finset.card_erase_of_mem ha, G.card_neighborFinset_eq_degree, regular, seenCard]
  have pHigh : p ∈ highExterior G root := Finset.mem_filter.mpr ⟨pOut, le_of_eq pRate.symm⟩
  have oneHigh := high_exterior_card_le_one G regular noSquare noTriangle noEight root
  have highExact : highExterior G root = {p} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr pHigh) (by simpa using oneHigh)).symm
  obtain ⟨_, highIncidence, covers, _⟩ := exterior_counts G noSquare noTriangle noEight root
  have markedCard : (markedOuter G root).card = 3 := by
    rw [highExact, Finset.sum_singleton, pRate] at highIncidence
    exact highIncidence.symm
  have unmarkedCount := card_unmarked_add_marked G regular noSquare root
  obtain ⟨star⟩ := medium_exterior_partition G noSquare noTriangle noEight (unmarkedOuter G root) covers
  have centerCard : star.centers.card = 3 := by
    have balance := star.card_centers_add
    omega
  let fiber (v : V) := star.fiber G v
  have chosenUnmarked (q : ↥two) : star.chosen q ∈ unmarkedOuter G root := covers q.1 q.2 (star.incidences q).1
  have branchUnmarkedCap (b : V) (hb : b ∈ G.neighborFinset root) (different : b ≠ a) :
      (branch G root b \ markedOuter G root).card ≤ 2 := by
    have seenB : b ∈ seen := seenExact.symm ▸ Finset.mem_erase.mpr ⟨different, hb⟩
    obtain ⟨_, x, xInB, xSeen⟩ := Finset.mem_filter.mp seenB
    obtain ⟨px, xOuter⟩ := (mem_outerNeighbors_iff G).mp xSeen
    have xMarked : x ∈ markedOuter G root := Finset.mem_filter.mpr ⟨xOuter, p, pHigh, px.symm⟩
    have subset : branch G root b \ markedOuter G root ⊆ (branch G root b).erase x := by
      intro z hz
      obtain ⟨zInB, notMarked⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_erase.mpr ⟨fun eq => notMarked (eq.symm ▸ xMarked), zInB⟩
    have fit := Finset.card_le_card subset
    rwa [Finset.card_erase_of_mem xInB, card_branch G regular ((G.mem_neighborFinset _ _).mp hb)] at fit
  have fiberShape (v : V) (inA : v ∈ arm) (active : (fiber v).Nonempty) :
      ∃ b ∈ G.neighborFinset root, b ≠ a ∧ (fiber v).image star.chosen ⊆ branch G root b \ markedOuter G root := by
    obtain ⟨b, hb, subset⟩ := medium_star_leaves_in_one_branch G noSquare noTriangle noEight
      star.chosen star.other (fun q => ⟨(star.incidences q).1, (star.incidences q).2.1, star.chosen_ne_other G q⟩) v active
    have different : b ≠ a := by
      intro eq
      obtain ⟨q, hq⟩ := active
      have hqv : star.other q = v := (Finset.mem_filter.mp hq).2
      have chosenB : star.chosen q ∈ branch G root b := subset (Finset.mem_image_of_mem star.chosen hq)
      have chosenA : star.chosen q ∈ arm :=
        show star.chosen q ∈ branch G root a from eq ▸ chosenB
      have otherA : star.other q ∈ arm := hqv.symm ▸ inA
      have qOut : q.1 ∈ outsideRadiusTwo G root := (Finset.mem_filter.mp q.2).1
      have nearA := (G.mem_neighborFinset _ _).mp ha
      exact star.chosen_ne_other G q (neighbor_in_branch_unique G noSquare
        (outside_ne_branch_parent G qOut nearA) chosenA otherA
        ((mem_outerNeighbors_iff G).mp (star.incidences q).1).1
        ((mem_outerNeighbors_iff G).mp (star.incidences q).2.1).1)
    refine ⟨b, hb, different, ?_⟩
    intro x hx
    obtain ⟨q, _, equal⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨subset hx, equal ▸ (Finset.mem_sdiff.mp (chosenUnmarked q)).2⟩
  have fiberCap (v : V) (inA : v ∈ arm) : (fiber v).card ≤ 2 := by
    by_cases active : (fiber v).Nonempty
    · obtain ⟨b, hb, different, subset⟩ := fiberShape v inA active
      have fit := (Finset.card_le_card subset).trans (branchUnmarkedCap b hb different)
      simpa only [Finset.card_image_of_injective _ star.chosen_injective] using fit
    · simp [Finset.not_nonempty_iff_eq_empty.mp active]
  let inside := two.attach.filter (fun q => star.other q ∈ arm)
  let insideCenters := star.centers ∩ arm
  have inCenter (q : ↥two) (hq : q ∈ inside) : star.other q ∈ insideCenters := Finset.mem_inter.mpr
    ⟨(star.incidences q).2.2.1, (Finset.mem_filter.mp hq).2⟩
  have insideBound : inside.card ≤ 2 * insideCenters.card := by
    calc
      _ = ∑ v ∈ insideCenters, (inside.filter (fun q => star.other q = v)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ h => inCenter _ h)
      _ ≤ ∑ _v ∈ insideCenters, 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have sub : inside.filter (fun q => star.other q = v) ⊆ fiber v := by
          intro q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hq).2⟩
        exact (Finset.card_le_card sub).trans (fiberCap v (Finset.mem_inter.mp hv).2)
      _ = _ := by simp [Nat.mul_comm]
  have outsideBound : (two.attach \ inside).card ≤ (arm \ star.centers).card := by
    apply Finset.card_le_card_of_injOn star.chosen
    · intro q hq
      have absent : star.other q ∉ arm := fun h => (Finset.mem_sdiff.mp hq).2
        (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      obtain ⟨_, x, hx, xNeighbor⟩ := Finset.mem_filter.mp (allMeet q.1 q.2)
      have pair := star.outer_neighbors_eq G q ▸ xNeighbor
      have equal := (Finset.mem_insert.mp pair).resolve_right (fun h => absent ((Finset.mem_singleton.mp h) ▸ hx))
      exact Finset.mem_sdiff.mpr ⟨equal ▸ hx, (star.incidences q).2.2.2⟩
    · intro q _ r _ same
      exact star.chosen_injective same
  have partitionMedia : (two.attach \ inside).card + inside.card = 6 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), Finset.card_attach, show two.card = 6 from mediumCard]
  have partitionArm : (arm \ star.centers).card + insideCenters.card = 3 := by
    rw [show insideCenters = arm ∩ star.centers from Finset.inter_comm _ _, Finset.card_sdiff_add_card_inter, armCard]
  have allInside : insideCenters.card = 3 := by
    have upper : insideCenters.card ≤ star.centers.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have insideExact : insideCenters = star.centers := Finset.eq_of_subset_of_card_le
    Finset.inter_subset_left (by omega)
  have centersArm : star.centers = arm := Finset.eq_of_subset_of_card_le
    (fun v hv => (Finset.mem_inter.mp (insideExact.symm ▸ hv)).2) (by omega)
  have fullFiber (v : V) (hv : v ∈ star.centers) : (fiber v).card = 2 := by
    have upper (w : V) (hw : w ∈ star.centers) : (fiber w).card ≤ 2 := fiberCap w (centersArm ▸ hw)
    by_contra unequal
    have strict := Finset.sum_lt_sum upper ⟨v, hv, lt_of_le_of_ne (upper v hv) unequal⟩
    have maps : (two.attach : Set ↥two).MapsTo star.other star.centers :=
      fun q _ => (star.incidences q).2.2.1
    have sum : (∑ w ∈ star.centers, (fiber w).card) = 6 := by
      change (∑ w ∈ star.centers, (two.attach.filter (fun q => star.other q = w)).card) = 6
      rw [← Finset.card_eq_sum_card_fiberwise maps, Finset.card_attach]
      exact mediumCard
    rw [sum, Finset.sum_const, nsmul_eq_mul, centerCard] at strict
    omega
  refine ⟨a, ha, missing, star, centersArm, ?_⟩
  intro v hv
  have full := fullFiber v hv
  obtain ⟨b, hb, different, subset⟩ := fiberShape v (centersArm ▸ hv) (Finset.card_pos.mp (by omega))
  refine ⟨full, b, hb, different, Finset.eq_of_subset_of_card_le subset ?_⟩
  rw [Finset.card_image_of_injective _ star.chosen_injective, full]
  exact branchUnmarkedCap b hb different

private theorem MediumExteriorPartition.chosen_image_eq_sdiff {root : V} {leaves : Finset V}
    (star : MediumExteriorPartition G root leaves)
    (covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ leaves) :
    (mediumExterior G root).attach.image star.chosen = leaves \ star.centers := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_sdiff.mpr ⟨covers q.1 q.2 (star.incidences q).1, (star.incidences q).2.2.2⟩
  · rw [Finset.card_image_of_injective _ star.chosen_injective, Finset.card_attach]
    have balance := Finset.card_sdiff_add_card_eq_card star.centers_subset
    have centerCount := star.card_centers_add
    omega

private theorem MediumStarLayout.branch_occupancy
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {root : V} {leaves : Finset V} {star : MediumExteriorPartition G root leaves}
    (layout : MediumStarLayout G star)
    (covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ leaves)
    {a : V} (ha : a ∈ G.neighborFinset root) :
    (star.centers ∩ branch G root a).card +
      (∑ c ∈ star.centers.attach.filter (fun c => (layout.target c).1 = a), (star.fiber G c.1).card) =
      (leaves ∩ branch G root a).card := by
  classical
  let two := mediumExterior G root
  let arm := branch G root a
  let outerInBranch := leaves ∩ arm
  let chosenInBranch := two.attach.filter (fun q => star.chosen q ∈ arm)
  let relevant := star.centers.attach.filter (fun c => (layout.target c).1 = a)
  let center (q : ↥two) : ↥star.centers := ⟨star.other q, (star.incidences q).2.2.1⟩
  have cover : chosenInBranch.image star.chosen = outerInBranch \ star.centers := by
    ext x
    constructor
    · intro hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨covers q.1 q.2 (star.incidences q).1, (Finset.mem_filter.mp hq).2⟩, (star.incidences q).2.2.2⟩
    · intro hx
      obtain ⟨inBranch, notCenter⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨inLeaves, inArm⟩ := Finset.mem_inter.mp inBranch
      have assigned : x ∈ two.attach.image star.chosen :=
        (star.chosen_image_eq_sdiff G covers).symm ▸ Finset.mem_sdiff.mpr ⟨inLeaves, notCenter⟩
      obtain ⟨q, hq, equal⟩ := Finset.mem_image.mp assigned
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, equal.symm ▸ inArm⟩, equal⟩
  have maps : (↑chosenInBranch : Set ↥two).MapsTo center relevant := by
    intro q hq
    have chosenArm : star.chosen q ∈ arm := (Finset.mem_filter.mp hq).2
    have inFiber : q ∈ star.fiber G (center q).1 := Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
    have chosenTarget : star.chosen q ∈ branch G root (layout.target (center q)).1 :=
      layout.target_mem (center q) (Finset.mem_image_of_mem star.chosen inFiber)
    have equal : (layout.target (center q)).1 = a := by
      by_contra different
      exact Finset.disjoint_left.mp
        (distinct_branches_disjoint G noSquare root (layout.target (center q)).2 ha different)
        chosenTarget chosenArm
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, equal⟩
  have fibers (v : ↥star.centers) (hv : v ∈ relevant) :
      chosenInBranch.filter (fun q => center q = v) = star.fiber G v.1 := by
    ext q
    constructor
    · intro hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, congrArg Subtype.val (Finset.mem_filter.mp hq).2⟩
    · intro hq
      have toV : center q = v := Subtype.ext (Finset.mem_filter.mp hq).2
      have inTarget : star.chosen q ∈ branch G root (layout.target v).1 :=
        layout.target_mem v (Finset.mem_image_of_mem star.chosen hq)
      have targetA : (layout.target v).1 = a := (Finset.mem_filter.mp hv).2
      have inA : star.chosen q ∈ branch G root a := targetA ▸ inTarget
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, inA⟩, toV⟩
  have sum : chosenInBranch.card = ∑ v ∈ relevant, (star.fiber G v.1).card := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    exact Finset.sum_congr rfl (fun v hv => congrArg Finset.card (fibers v hv))
  have shared : outerInBranch ∩ star.centers = star.centers ∩ arm := by
    ext x
    constructor
    · intro hx
      obtain ⟨left, center⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨center, (Finset.mem_inter.mp left).2⟩
    · intro hx
      obtain ⟨center, inArm⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨star.centers_subset center, inArm⟩, center⟩
  have balance := Finset.card_sdiff_add_card_inter outerInBranch star.centers
  rw [shared, ← cover, Finset.card_image_of_injective _ star.chosen_injective, sum, Nat.add_comm] at balance
  exact balance

/-- With no high exterior vertex and eight medium exterior vertices, a radius-two ball has
four possible medium centers. Their stars have simple unordered branch pairs and each branch
accounts for exactly three vertices by counting centers and incoming chosen leaves. -/
theorem eight_medium_vertices_have_four_centers
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {root : V}
    (noHigh : (highExterior G root).card = 0) (mediumCard : (mediumExterior G root).card = 8) :
    ∃ (star : MediumExteriorPartition G root (secondLayer G root)) (layout : MediumStarLayout G star),
      star.centers.card = 4 ∧
        (∀ c ∈ star.centers, (star.fiber G c).card ≤ 3) ∧
        (∀ a ∈ G.neighborFinset root, (star.centers ∩ branch G root a).card +
          (∑ c ∈ star.centers.attach.filter (fun c => (layout.target c).1 = a), (star.fiber G c.1).card) = 3) := by
  classical
  have unmarked : unmarkedOuter G root = secondLayer G root := by
    simp [unmarkedOuter, markedOuter, Finset.card_eq_zero.mp noHigh]
  have covers : ∀ p ∈ mediumExterior G root, outerNeighbors G root p ⊆ secondLayer G root := by
    simpa only [unmarked] using (exterior_counts G noSquare noTriangle noEight root).2.2.1
  obtain ⟨star⟩ := medium_exterior_partition G noSquare noTriangle noEight (secondLayer G root) covers
  obtain ⟨layout⟩ := medium_star_layout G noSquare noTriangle noEight star star.centers_subset
  have centerCount := star.card_centers_add
  have leafCount := card_secondLayer G regular noSquare root
  refine ⟨star, layout, by omega, ?_, ?_⟩
  · intro c hc
    exact (star.fiber_le_exterior_degree c).trans
      (outer_vertex_has_at_most_three_exterior_neighbors G regular (star.centers_subset hc))
  · intro a ha
    have subset : branch G root a ⊆ secondLayer G root := fun x hx => Finset.mem_biUnion.mpr ⟨a, ha, hx⟩
    have occupancy := layout.branch_occupancy G noSquare covers ha
    rwa [Finset.inter_eq_right.mpr subset, card_branch G regular ((G.mem_neighborFinset _ _).mp ha)] at occupancy

end Erdos64
