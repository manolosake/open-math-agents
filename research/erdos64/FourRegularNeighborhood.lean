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

/-- A radius-two neighborhood has the root, four neighbors, and twelve further vertices. -/
theorem four_regular_order_lower_bound [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    17 ≤ Fintype.card V := by
  obtain ⟨root⟩ := ‹Nonempty V›
  have notJoined : root ∉ G.neighborFinset root ∪ secondLayer G root := by
    simp [center_not_mem_secondLayer G root]
  have ballCard : (insert root (G.neighborFinset root ∪ secondLayer G root)).card = 17 := by
    rw [Finset.card_insert_of_notMem notJoined,
      Finset.card_union_of_disjoint (first_and_second_layers_disjoint G noTriangle root),
      G.card_neighborFinset_eq_degree, regular, card_secondLayer G regular noSquare root]
  exact ballCard ▸ Finset.card_le_univ _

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

/-- A four-edge simple path between distinct branches closes to an eight-cycle through the root. -/
theorem eight_cycle_of_outer_path
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {root a b : V} (ha : G.Adj root a) (hb : G.Adj root b) (hab : a ≠ b)
    (path : Fin 5 ↪ V) (outer : ∀ i, path i ∈ secondLayer G root)
    (chain : ∀ i : Fin 4, G.Adj (path i.castSucc) (path i.succ))
    (start : G.Adj a (path 0)) (finish : G.Adj b (path 4)) : cycleGraph 8 ⊑ G := by
  have away (i : Fin 5) : path i ≠ root := by
    intro eq
    exact center_not_mem_secondLayer G root (eq ▸ outer i)
  have awayA (i : Fin 5) : path i ≠ a := by
    intro eq
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr ha) (eq ▸ outer i)
  have awayB (i : Fin 5) : path i ≠ b := by
    intro eq
    exact Finset.disjoint_left.mp (first_and_second_layers_disjoint G noTriangle root)
      ((G.mem_neighborFinset _ _).mpr hb) (eq ▸ outer i)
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

/-- In this branch, any graph without an eight-cycle has at least twenty-three vertices. -/
theorem four_regular_no_eight_order_lower_bound [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) : 23 ≤ Fintype.card V := by
  obtain ⟨root⟩ := ‹Nonempty V›
  let near := G.neighborFinset root
  let outer := secondLayer G root
  let ball := insert root (near ∪ outer)
  let outside := Finset.univ \ ball
  have layersDisjoint : Disjoint near outer := first_and_second_layers_disjoint G noTriangle root
  have outerCard : outer.card = 12 := card_secondLayer G regular noSquare root
  have notJoined : root ∉ near ∪ outer := by
    simp [near, outer, center_not_mem_secondLayer G root]
  have ballCard : ball.card = 17 := by
    change (insert root (near ∪ outer)).card = 17
    rw [Finset.card_insert_of_notMem notJoined, Finset.card_union_of_disjoint layersDisjoint, outerCard]
    simp [near, G.card_neighborFinset_eq_degree, regular]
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
      have out : y ∈ outside := by simp [outside, ball, yNotRoot, first, second]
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
  have partition := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ball)
  change outside.card + ball.card = _ at partition
  simp only [Finset.card_univ] at partition
  change (edgesBetween G outer outer).card ≤ 12 at internal
  omega

theorem eight_cycle_for_order_le_twenty_two [Nonempty V]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (small : Fintype.card V ≤ 22) : cycleGraph 8 ⊑ G := by
  by_contra absent
  have large := four_regular_no_eight_order_lower_bound G regular noSquare noTriangle absent
  omega

end Erdos64
