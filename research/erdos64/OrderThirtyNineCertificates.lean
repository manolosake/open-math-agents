import Mathlib

/-! Certificate checker for the seven order-39 radius-two templates. Each inner-edge pair
excluded by a table has a checked cycle or degree obstruction. -/

namespace Erdos64Order39Certificates

open SimpleGraph

/-- The proposed inner edges between distinct branches, in lexicographic leaf order. -/
def proposedEdges : Array (Nat × Nat) :=
  ((List.range 12).flatMap fun x => (List.range 12).filterMap fun y =>
    if x < y ∧ x / 3 != y / 3 then some (x + 5, y + 5) else none).toArray

def sameUndirectedEdge (u v : Nat) (edge : Nat × Nat) : Bool :=
  (u == edge.1 && v == edge.2) || (u == edge.2 && v == edge.1)

private def augmentedEdge (base : Array Nat) (first second : Nat × Nat) (u v : Nat) : Bool :=
  base[u]!.testBit v || sameUndirectedEdge u v first || sameUndirectedEdge u v second

/-- Tag one encodes a vertex whose augmented degree exceeds four. Other nonzero tags encode
an explicit short cycle. Each of those cycle vertices is packed in one five-bit field. -/
def validWitness (base : Array Nat) (first second : Nat × Nat) (word : Nat) : Bool :=
  let tag := word % 16
  let edge := augmentedEdge base first second
  if tag == 1 then
    let vertex := word / 16
    vertex < base.size && 5 ≤ ((List.range base.size).filter (edge vertex)).length
  else
    if tag == 3 || tag == 4 || tag == 8 then
      let vertices := ((List.range tag).map (fun i => (word >>> (4 + 5*i)) % 32)).toArray
      vertices.toList.all (fun v => v < base.size) && decide vertices.toList.Nodup &&
        (List.range tag).all (fun i => edge vertices[i]! vertices[(i+1)%tag]!)
    else false

/-- Every absent edge of the compatibility table has a checked graph obstruction. -/
def checkWitnesses (base rows : Array Nat) (witnesses : Array (Array Nat)) : Bool :=
  (List.range proposedEdges.size).all fun i =>
    (List.range (proposedEdges.size - i - 1)).all fun k =>
      let j := i + 1 + k
      rows[i]!.testBit j || validWitness base proposedEdges[i]! proposedEdges[j]! (witnesses[i]!)[k]!

private theorem forbidden_short_labels {V : Type} (G : SimpleGraph V)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {k : Nat} (kPos : 0 < k)
    (short : k = 3 ∨ k = 4 ∨ k = 8) (labels : Fin k ↪ V)
    (step : ∀ i : Fin k, G.Adj (labels i) (labels ⟨(i.val + 1) % k, Nat.mod_lt _ kPos⟩)) : False := by
  rcases short with three | four | eight
  · subst k
    exact noTriangle (labels 0) (labels 1) (labels 2) (step 0) (step 1) (step 2)
  · subst k
    have bad := noSquare (labels 0) (labels 1) (labels 2) (labels 3) (step 0) (step 1) (step 2) (step 3)
    exact bad.elim (fun eq => (by decide : (0 : Fin 4) ≠ 2) (labels.injective eq))
      (fun eq => (by decide : (1 : Fin 4) ≠ 3) (labels.injective eq))
  · subst k
    apply noEight
    refine ⟨⟨⟨labels, ?_⟩, labels.injective⟩⟩
    intro i j e
    rcases (cycleGraph_adj (n := 6)).mp e with forward | reverse
    · have eq : i = j + 1 := sub_eq_iff_eq_add'.mp forward
      subst i
      exact (step j).symm
    · have eq : j = i + 1 := sub_eq_iff_eq_add'.mp reverse
      subst j
      exact step i

/-- A validated packed witness obstructs any embedding of its template and selected edges. -/
theorem valid_witness_obstructs_embedding {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {base : Array Nat} {first second : Nat × Nat} {word : Nat}
    (check : validWitness base first second word = true) (labels : Fin base.size ↪ V)
    (maps : ∀ u v : Fin base.size, augmentedEdge base first second u.1 v.1 = true → G.Adj (labels u) (labels v)) : False := by
  classical
  let tag := word % 16
  let edge := augmentedEdge base first second
  by_cases one : tag = 1
  · let vertex := word / 16
    have data : vertex < base.size ∧ 5 ≤ ((List.range base.size).filter (edge vertex)).length := by
      simpa [validWitness, show word % 16 = 1 from one, edge, vertex] using check
    let x : Fin base.size := ⟨vertex, data.1⟩
    let nearby := ((List.range base.size).filter (edge vertex)).toFinset
    have nearbyBound : 5 ≤ nearby.card := by
      change 5 ≤ ((List.range base.size).filter (edge vertex)).toFinset.card
      rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      exact data.2
    have good (v : ↥nearby) : v.1 < base.size ∧ edge vertex v.1 = true := by
      obtain ⟨bound, ok⟩ := List.mem_filter.mp (List.mem_toFinset.mp v.2)
      exact ⟨List.mem_range.mp bound, ok⟩
    let f (v : ↥nearby) : V := labels ⟨v.1, (good v).1⟩
    have into : f '' (↑nearby.attach : Set ↥nearby) ⊆ ↑(G.neighborFinset (labels x)) := by
      rintro _ ⟨v, _, rfl⟩
      exact (G.mem_neighborFinset _ _).mpr (maps x ⟨v.1, (good v).1⟩ (good v).2)
    have fit : nearby.attach.card ≤ (G.neighborFinset (labels x)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro v hv
        exact into ⟨v, hv, rfl⟩
      · intro u _ v _ eq
        exact Subtype.ext (congrArg Fin.val (labels.injective eq))
    rw [Finset.card_attach, G.card_neighborFinset_eq_degree, regular] at fit
    omega
  · have cycleTag : (tag == 3 || tag == 4 || tag == 8) = true := by
      by_contra notCycle
      have tagNotOne : (tag == 1) = false := Bool.eq_false_iff.mpr (by simpa using one)
      have tagNotCycle := Bool.eq_false_iff.mpr notCycle
      simp only [validWitness, ← show tag = word % 16 from rfl, tagNotOne, tagNotCycle,
        Bool.false_eq_true, if_false] at check
    have short : tag = 3 ∨ tag = 4 ∨ tag = 8 := by simpa [Bool.or_eq_true, or_assoc] using cycleTag
    have positive : 0 < tag := by omega
    let vertices := ((List.range tag).map (fun i => (word >>> (4 + 5*i)) % 32)).toArray
    have data : vertices.toList.all (fun v => v < base.size) = true ∧ vertices.toList.Nodup ∧
        (List.range tag).all (fun i => edge vertices[i]! vertices[(i+1)%tag]!) = true := by
      have tagNotOne : (tag == 1) = false := Bool.eq_false_iff.mpr (by simpa using one)
      simpa only [validWitness, ← show tag = word % 16 from rfl, tagNotOne, cycleTag,
        Bool.false_eq_true, if_false, if_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc, edge, vertices] using check
    have vertexSize : vertices.size = tag := by simp [vertices]
    have validIndex (i : Fin tag) : i.1 < vertices.size := vertexSize.symm ▸ i.2
    let address (i : Fin tag) : Nat := vertices[i.1]'(validIndex i)
    have addressEq (i : Fin tag) : address i = vertices[i.1]! :=
      (getElem!_pos vertices i.val (validIndex i)).symm
    have addressIn (i : Fin tag) : address i ∈ vertices.toList := by
      have inList : i.val < vertices.toList.length := by simpa using validIndex i
      have member := List.getElem_mem inList
      simpa only [address, Array.getElem_toList] using member
    have bounded (i : Fin tag) : address i < base.size :=
      of_decide_eq_true (List.all_eq_true.mp data.1 _ (addressIn i))
    have injectiveAddress : Function.Injective address := by
      intro i j eq
      have iList : i.val < vertices.toList.length := by simpa using validIndex i
      have jList : j.val < vertices.toList.length := by simpa using validIndex j
      have listEq : vertices.toList.get ⟨i.val, iList⟩ = vertices.toList.get ⟨j.val, jList⟩ := by
        simpa [address, List.get_eq_getElem] using eq
      have same := (List.nodup_iff_injective_get.mp data.2.1) listEq
      exact Fin.ext (congrArg (fun t : Fin vertices.toList.length => t.val) same)
    let cycleLabels : Fin tag ↪ V := ⟨fun i => labels ⟨address i, bounded i⟩,
      fun i j eq => injectiveAddress (congrArg Fin.val (labels.injective eq))⟩
    apply forbidden_short_labels G noSquare noTriangle noEight positive short cycleLabels
    intro i
    let j : Fin tag := ⟨(i.val+1)%tag, Nat.mod_lt _ positive⟩
    have closes := List.all_eq_true.mp data.2.2 i.val (List.mem_range.mpr i.2)
    rw [← addressEq i, ← show address j = vertices[(i.val+1)%tag]! from addressEq j] at closes
    exact maps ⟨address i, bounded i⟩ ⟨address j, bounded j⟩ closes



/-- An accepted pair has no common third acceptable edge in the encoded table. -/
def triangleFreeRows (rows : Array Nat) : Bool :=
  (List.range rows.size).all fun i => (List.range rows.size).all fun j =>
    !rows[i]!.testBit j || (rows[i]! &&& rows[j]! == 0)

theorem encoded_pair_relation_triangle_free (rows : Array Nat) (h : triangleFreeRows rows = true)
    {i j k : Nat} (hi : i < rows.size) (hj : j < rows.size)
    (ij : rows[i]!.testBit j = true) (ik : rows[i]!.testBit k = true) (jk : rows[j]!.testBit k = true) : False := by
  have iCheck := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
  have jCheck := (List.all_eq_true.mp iCheck) j (List.mem_range.mpr hj)
  have noShared : rows[i]! &&& rows[j]! = 0 := by simpa [ij] using jCheck
  have bit := congrArg (fun n : Nat => n.testBit k) noShared
  simp [ik, jk] at bit

/-- A nonedge of the compatibility table comes with a forbidden graph witness. -/
private theorem checkedPairIsCompatible {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) {base rows : Array Nat} {witnesses : Array (Array Nat)}
    (checked : checkWitnesses base rows witnesses = true) {i j : Fin proposedEdges.size} (ordered : i < j)
    (labels : Fin base.size ↪ V)
    (maps : ∀ u v : Fin base.size,
      augmentedEdge base proposedEdges[i.1]! proposedEdges[j.1]! u.1 v.1 = true → G.Adj (labels u) (labels v)) :
    rows[i.1]!.testBit j.1 = true := by
  let offset := j.1 - i.1 - 1
  have lt : i.1 < j.1 := ordered
  have next : i.1 + 1 + offset = j.1 := by omega
  have bounded : offset < proposedEdges.size - i.1 - 1 := by
    have := j.2
    omega
  have row := List.all_eq_true.mp checked i.1 (List.mem_range.mpr i.2)
  have item := List.all_eq_true.mp row offset (List.mem_range.mpr bounded)
  change (rows[i.1]!.testBit (i.1 + 1 + offset) ||
    validWitness base proposedEdges[i.1]! proposedEdges[i.1 + 1 + offset]! (witnesses[i.1]!)[offset]!) = true at item
  rw [next] at item
  have cases : rows[i.1]!.testBit j.1 = true ∨
      validWitness base proposedEdges[i.1]! proposedEdges[j.1]! (witnesses[i.1]!)[offset]! = true := by
    simpa only [Bool.or_eq_true] using item
  rcases cases with compatible | witness
  · exact compatible
  · exact (valid_witness_obstructs_embedding G regular noSquare noTriangle noEight witness labels maps).elim

/-- The base graph, pair compatibility rows, and explicit obstruction certificates for one
template. -/
structure Order39Template where
  base : Array Nat
  compatibility : Array Nat
  witnesses : Array (Array Nat)

private theorem proposedEdges_count : proposedEdges.size = 54 := by decide

private def checkRow (base rows : Array Nat) (witnesses : Array (Array Nat)) (i : Nat) : Bool :=
  (List.range (proposedEdges.size - i - 1)).all fun k =>
    let j := i + 1 + k
    rows[i]!.testBit j || validWitness base proposedEdges[i]! proposedEdges[j]! (witnesses[i]!)[k]!

private theorem check_all_rows (base rows : Array Nat) (witnesses : Array (Array Nat))
    (h : ∀ i : Fin 54, checkRow base rows witnesses i.1 = true) : checkWitnesses base rows witnesses = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have bounded := List.mem_range.mp hi
  rw [proposedEdges_count] at bounded
  exact h ⟨i, bounded⟩

namespace Pattern0

def rows : Array Nat := #[0, 17979214137393152, 17979214137393152, 31267361914880, 31267361914880, 31267361914880, 3908420239360, 3908420239360, 3908420239360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 448, 448, 448, 56, 56, 56, 448, 448, 448, 56, 56, 56, 6, 6, 6, 6, 6, 6, 6, 6, 6]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 2, 393218, 3670018, 29360132, 131076, 262148, 524296, 1048584, 2097160, 4194320, 8388624, 16777232, 576, 1088, 2176, 4224, 8320, 16640, 33024, 65792]

def witnesses : Array (Array Nat) := #[
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[5280340, 6377506378328, 6944442061400, 7511377744472, 7773744042584, 8322946208344, 8872702022232, 129, 156259, 173155, 6098891915880, 6648647729768, 7198403543656, 7765339226728, 8315095040616, 8864850854504, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6105635244696, 6654837410456, 7204593224344, 8078867057304, 8645802740376, 9212738423448, 6098873107624, 6648628921512, 7198384735400, 7765320418472, 8315076232360, 8864832046248, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[6377506378840, 6944442061912, 7511377744984, 7773744043096, 8322946208856, 8872702022744, 129, 156259, 173155, 6098892440168, 6648648254056, 7198404067944, 7765339751016, 8315095564904, 8864851378792, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6098873123992, 6648628937880, 7198384751768, 7765320434840, 8315076248728, 8864832062616, 6105635244712, 6654837410472, 7204593224360, 8078867057320, 8645802740392, 9212738423464, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[6346324, 6870612, 8078867093080, 8645802776152, 9212738459224, 129, 156259, 173155, 5849700, 6944749863528, 7511685546600, 7765357052520, 8315112866408, 8864868680296, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6133860435096, 6654599365784, 7204355179672, 0, 0, 0, 6133859894440, 6654599365800, 7204355179688, 0, 0, 0, 8078867057336, 8645802740408, 9212738423480, 7765320451784, 8315076265672, 8864832079560, 7765320451800, 8315076265688, 8864832079576],
  #[6871124, 8078867093592, 8645802776664, 9212738459736, 129, 156259, 173155, 6377831481960, 6373988, 7511702848104, 7765357576808, 8315113390696, 8864869204584, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6105380422808, 6683616248984, 7204892050584, 0, 0, 0, 6105380422824, 6683615708328, 7204892050600, 0, 0, 0, 7765320468152, 8315076282040, 8864832095928, 8078867057352, 8645802740424, 9212738423496, 7765320468184, 8315076282072, 8864832095960],
  #[8078867094104, 8645802777176, 9212738460248, 129, 156259, 173155, 6377848783464, 6944784466536, 6898276, 7765358101096, 8315113914984, 8864869728872, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6105917293720, 6655673107608, 7233372062872, 0, 0, 0, 6105917293736, 6655673107624, 7233371522216, 0, 0, 0, 7765320484536, 8315076298424, 8864832112312, 7765320484552, 8315076298440, 8864832112328, 8078867057368, 8645802740440, 9212738423512],
  #[7937108, 8461396, 129, 156259, 173155, 6098928091752, 6648683905640, 7198439719528, 7422564, 8646145688168, 9213081371240, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 0, 0, 0, 7783127876760, 8322657289368, 8872413103256, 0, 0, 0, 7783127336104, 8322657289384, 8872413103272, 7783145735864, 8322657289912, 8872413103800, 7783145195208, 8322657289928, 8872413103816, 7783145195224, 8322657289944, 8872413103832],
  #[8461908, 129, 156259, 173155, 6098928616040, 6648684429928, 7198440243816, 8079227306600, 7946852, 9213098672744, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 0, 0, 0, 7773438346392, 8332883690648, 8872949974168, 0, 0, 0, 7773438346408, 8332883149992, 8872949974184, 7773438346936, 8332901549752, 8872949974712, 7773438346952, 8332901009096, 8872949974728, 7773438346968, 8332901009112, 8872949974744],
  #[129, 156259, 173155, 6098929140328, 6648684954216, 7198440768104, 8079244608104, 8646180291176, 8471140, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 0, 0, 0, 7773975217304, 8323731031192, 8882639504536, 0, 0, 0, 7773975217320, 8323731031208, 8882638963880, 7773975217848, 8323731031736, 8882657363640, 7773975217864, 8323731031752, 8882656822984, 7773975217880, 8323731031768, 8882656823000],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259, 156259],
  #[173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155, 173155],
  #[97, 97, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 5874324, 6654616143000, 7204371956888, 7765357077144, 8315112891032, 8864868704920, 5874852, 6654616143016, 7204371956904, 7765357077672, 8315112891560, 8864868705448, 8078867057848, 8645802740920, 9212738423992, 7765320976072, 8315076789960, 8864832603848, 7765320976088, 8315076789976, 8864832603864],
  #[97, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6105397200024, 6398612, 7204908827800, 7765357601432, 8315113415320, 8864869229208, 6105397200040, 6399140, 7204908827816, 7765357601960, 8315113415848, 8864869229736, 7765320992440, 8315076806328, 8864832620216, 8078867057864, 8645802740936, 9212738424008, 7765320992472, 8315076806360, 8864832620248],
  #[97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6105934070936, 6655689884824, 6922900, 7765358125720, 8315113939608, 8864869753496, 6105934070952, 6655689884840, 6923428, 7765358126248, 8315113940136, 8864869754024, 7765321008824, 8315076822712, 8864832636600, 7765321008840, 8315076822728, 8864832636616, 8078867057880, 8645802740952, 9212738424024],
  #[97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6098928116376, 6648683930264, 7198439744152, 7447188, 8322674066584, 8872429880472, 6098928116904, 6648683930792, 7198439744680, 7447716, 8322674066600, 8872429880488, 7808939460280, 8322674067128, 8872429881016, 7808939460296, 8322674067144, 8872429881032, 7808939460312, 8322674067160, 8872429881048],
  #[97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6098928640664, 6648684454552, 7198440268440, 7773455123608, 7971476, 8872966751384, 6098928641192, 6648684455080, 7198440268968, 7773455123624, 7972004, 8872966751400, 7773455124152, 8358695274168, 8872966751928, 7773455124168, 8358695274184, 8872966751944, 7773455124184, 8358695274200, 8872966751960],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 129, 129, 129, 129, 129, 129, 6098929164952, 6648684978840, 7198440792728, 7773991994520, 8323747808408, 8495764, 6098929165480, 6648684979368, 7198440793256, 7773991994536, 8323747808424, 8496292, 7773991995064, 8323747808952, 8908451088056, 7773991995080, 8323747808968, 8908451088072, 7773991995096, 8323747808984, 8908451088088],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129, 129],
  #[6346388, 6870676, 8078867093144, 8645802776216, 9212738459288, 6211160769704, 6944749929640, 7511685612712, 7765357118632, 8315112932520, 8864868746408, 7773744042680, 8322946208440, 8872702022328, 7765339326152, 8315095140040, 8864850953928, 7765339326168, 8315095140056, 8864850953944],
  #[6871188, 8078867093656, 8645802776728, 9212738459800, 6377831548072, 6760916583592, 7511702914216, 7765357642920, 8315113456808, 8864869270696, 7765339342520, 8315095156408, 8864850970296, 7773744042696, 8322946208456, 8872702022344, 7765339342552, 8315095156440, 8864850970328],
  #[8078867094168, 8645802777240, 9212738460312, 6377848849576, 6944784532648, 7310672397480, 7765358167208, 8315113981096, 8864869794984, 7765339358904, 8315095172792, 8864850986680, 7765339358920, 8315095172808, 8864850986696, 7773744042712, 8322946208472, 8872702022360],
  #[7937172, 8461460, 6098928157864, 6648683971752, 7198439785640, 7860428211368, 8646145754280, 9213081437352, 7860428211896, 8322724923064, 8872480736952, 7860428211912, 8322724923080, 8872480736968, 7860428211928, 8322724923096, 8872480736984],
  #[8461972, 6098928682152, 6648684496040, 7198440309928, 8079227372712, 8410184025256, 9213098738856, 7773505980088, 8410184025784, 8873017607864, 7773505980104, 8410184025800, 8873017607880, 7773505980120, 8410184025816, 8873017607896],
  #[6098929206440, 6648685020328, 7198440834216, 8079244674216, 8646180357288, 8959939839144, 7774042851000, 8323798664888, 8959939839672, 7774042851016, 8323798664904, 8959939839688, 7774042851032, 8323798664920, 8959939839704],
  #[6346404, 6870692, 8078867093160, 8645802776232, 9212738459304, 7773744043192, 8322946208952, 8872702022840, 7765339850440, 8315095664328, 8864851478216, 7765339850456, 8315095664344, 8864851478232],
  #[6871204, 8078867093672, 8645802776744, 9212738459816, 7765339866808, 8315095680696, 8864851494584, 7773744043208, 8322946208968, 8872702022856, 7765339866840, 8315095680728, 8864851494616],
  #[8078867094184, 8645802777256, 9212738460328, 7765339883192, 8315095697080, 8864851510968, 7765339883208, 8315095697096, 8864851510984, 7773744043224, 8322946208984, 8872702022872],
  #[7937188, 8461476, 7878144951992, 8322741700280, 8872497514168, 7878144952008, 8322741700296, 8872497514184, 7878144952024, 8322741700312, 8872497514200],
  #[8461988, 7773522757304, 8427900765880, 8873034385080, 7773522757320, 8427900765896, 8873034385096, 7773522757336, 8427900765912, 8873034385112],
  #[7774059628216, 8323815442104, 8977656579768, 7774059628232, 8323815442120, 8977656579784, 7774059628248, 8323815442136, 8977656579800],
  #[7937204, 8461492, 7895878469320, 8646145787592, 9213081470664, 7895878469336, 8646145787608, 9213081470680],
  #[8462004, 8079227406024, 8445634283208, 9213098772168, 8079227406040, 8445634283224, 9213098772184],
  #[8079244707528, 8646180390600, 8995390097096, 8079244707544, 8646180390616, 8995390097112],
  #[7937220, 8461508, 7913595209432, 8646145803992, 9213081487064],
  #[8462020, 8079227422424, 8463351023320, 9213098788568],
  #[8079244723928, 8646180407000, 9013106837208],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern0

namespace Pattern1

def rows : Array Nat := #[17979214137393152, 0, 0, 7650410496, 7784628224, 8053063680, 2013265920, 3087007744, 5234491392, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 456, 464, 480, 120, 184, 312, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 2, 131074, 262146, 393220, 3670020, 29360132, 524296, 1048584, 2097160, 4194320, 8388624, 16777232, 320, 384, 2560, 4608, 8704, 17408, 33792, 66560]

def witnesses : Array (Array Nat) := #[
  #[145, 161, 6105636311128, 6654838476888, 7204594290776, 7773745090648, 8322947256408, 8872703070296, 139875, 145, 161, 6098891391592, 6648647205480, 7198403019368, 7765338702440, 8315094516328, 8864850330216, 140403, 145, 161, 6098891391608, 6648647205496, 7198403019384, 7765338702456, 8315094516344, 8864850330232, 129, 129, 129, 129, 129, 129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[6346324, 6870612, 8079940834904, 8646876517976, 9213812201048, 139875, 145, 161, 5849700, 6945823605352, 7512759288424, 7765357052520, 8315112866408, 8864868680296, 140403, 145, 161, 5849716, 6945823605368, 7512759288440, 7765357052536, 8315112866424, 8864868680312, 0, 6654599365768, 7204355179656, 0, 0, 0, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 8079940799160, 8646876482232, 9213812165304, 7765320451784, 8315076265672, 8864832079560, 7765320451800, 8315076265688, 8864832079576],
  #[6871124, 8079940835416, 8646876518488, 9213812201560, 139875, 145, 161, 6378905223784, 6373988, 7512776589928, 7765357576808, 8315113390696, 8864869204584, 140403, 145, 161, 6378905223800, 6374004, 7512776589944, 7765357576824, 8315113390712, 8864869204600, 6105380422792, 0, 7204892050568, 0, 0, 0, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765320468152, 8315076282040, 8864832095928, 8079940799176, 8646876482248, 9213812165320, 7765320468184, 8315076282072, 8864832095960],
  #[8079940835928, 8646876519000, 9213812202072, 139875, 145, 161, 6378922525288, 6945858208360, 6898276, 7765358101096, 8315113914984, 8864869728872, 140403, 145, 161, 6378922525304, 6945858208376, 6898292, 7765358101112, 8315113915000, 8864869728888, 6105917293704, 6655673107592, 0, 0, 0, 0, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765320484536, 8315076298424, 8864832112312, 7765320484552, 8315076298440, 8864832112328, 8079940799192, 8646876482264, 9213812165336],
  #[7937108, 8461396, 139875, 145, 161, 6098928091752, 6648683905640, 7198439719528, 7422564, 8647219429992, 9214155113064, 140403, 145, 161, 6098928091768, 6648683905656, 7198439719544, 7422580, 8647219430008, 9214155113080, 0, 0, 0, 0, 8322657289352, 8872413103240, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7783018817208, 8322657289912, 8872413103800, 7783018817736, 8322657289928, 8872413103816, 7783018818264, 8322657289944, 8872413103832],
  #[8461908, 139875, 145, 161, 6098928616040, 6648684429928, 7198440243816, 8080301048424, 7946852, 9214172414568, 140403, 145, 161, 6098928616056, 6648684429944, 7198440243832, 8080301048440, 7946868, 9214172414584, 0, 0, 0, 7773438346376, 0, 8872949974152, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773438346936, 8332774631096, 8872949974712, 7773438346952, 8332774631624, 8872949974728, 7773438346968, 8332774632152, 8872949974744],
  #[139875, 145, 161, 6098929140328, 6648684954216, 7198440768104, 8080318349928, 8647254033000, 8471140, 140403, 145, 161, 6098929140344, 6648684954232, 7198440768120, 8080318349944, 8647254033016, 8471156, 0, 0, 0, 7773975217288, 8323731031176, 0, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773975217848, 8323731031736, 8882530444984, 7773975217864, 8323731031752, 8882530445512, 7773975217880, 8323731031768, 8882530446040],
  #[139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875, 139875],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[6346340, 6870628, 8079940834920, 8646876517992, 9213812201064, 140403, 145, 161, 6159655240312, 6945823621752, 7512759304824, 7765357068920, 8315112882808, 8864868696696, 5874308, 6654616142984, 7204371956872, 7765357077128, 8315112891016, 8864868704904, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 8079940799672, 8646876482744, 9213812165816, 7765320976072, 8315076789960, 8864832603848, 7765320976088, 8315076789976, 8864832603864],
  #[6871140, 8079940835432, 8646876518504, 9213812201576, 140403, 145, 161, 6378905240184, 6709411054200, 7512776606328, 7765357593208, 8315113407096, 8864869220984, 6105397200008, 6398596, 7204908827784, 7765357601416, 8315113415304, 8864869229192, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765320992440, 8315076806328, 8864832620216, 8079940799688, 8646876482760, 9213812165832, 7765320992472, 8315076806360, 8864832620248],
  #[8079940835944, 8646876519016, 9213812202088, 140403, 145, 161, 6378922541688, 6945858224760, 7259166868088, 7765358117496, 8315113931384, 8864869745272, 6105934070920, 6655689884808, 6922884, 7765358125704, 8315113939592, 8864869753480, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765321008824, 8315076822712, 8864832636600, 7765321008840, 8315076822728, 8864832636616, 8079940799704, 8646876482776, 9213812165848],
  #[7937124, 8461412, 140403, 145, 161, 6098928108152, 6648683922040, 7198439735928, 7808922681976, 8647219446392, 9214155129464, 6098928116360, 6648683930248, 7198439744136, 7447172, 8322674066568, 8872429880456, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7808922683064, 8322674067128, 8872429881016, 7808922683080, 8322674067144, 8872429881032, 7808922683096, 8322674067160, 8872429881048],
  #[8461924, 140403, 145, 161, 6098928632440, 6648684446328, 7198440260216, 8080301064824, 8358678495864, 9214172430968, 6098928640648, 6648684454536, 7198440268424, 7773455123592, 7971460, 8872966751368, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773455124152, 8358678496952, 8872966751928, 7773455124168, 8358678496968, 8872966751944, 7773455124184, 8358678496984, 8872966751960],
  #[140403, 145, 161, 6098929156728, 6648684970616, 7198440784504, 8080318366328, 8647254049400, 8908434309752, 6098929164936, 6648684978824, 7198440792712, 7773991994504, 8323747808392, 8495748, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773991995064, 8323747808952, 8908434310840, 7773991995080, 8323747808968, 8908434310856, 7773991995096, 8323747808984, 8908434310872],
  #[140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403, 140403],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[6346356, 6870644, 8079940834936, 8646876518008, 9213812201080, 5891204, 6654632920200, 7204388734088, 7765357094024, 8315112907912, 8864868721800, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 8079940800184, 8646876483256, 9213812166328, 7765321500360, 8315077314248, 8864833128136, 7765321500376, 8315077314264, 8864833128152],
  #[6871156, 8079940835448, 8646876518520, 9213812201592, 6105413977224, 6415492, 7204925605000, 7765357618312, 8315113432200, 8864869246088, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765321516728, 8315077330616, 8864833144504, 8079940800200, 8646876483272, 9213812166344, 7765321516760, 8315077330648, 8864833144536],
  #[8079940835960, 8646876519032, 9213812202104, 6105950848136, 6655706662024, 6939780, 7765358142600, 8315113956488, 8864869770376, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765321533112, 8315077347000, 8864833160888, 7765321533128, 8315077347016, 8864833160904, 8079940800216, 8646876483288, 9213812166360],
  #[7937140, 8461428, 6098928133256, 6648683947144, 7198439761032, 7464068, 8322690843784, 8872446657672, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7826639423160, 8322690844344, 8872446658232, 7826639423176, 8322690844360, 8872446658248, 7826639423192, 8322690844376, 8872446658264],
  #[8461940, 6098928657544, 6648684471432, 7198440285320, 7773471900808, 7988356, 8872983528584, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773471901368, 8376395237048, 8872983529144, 7773471901384, 8376395237064, 8872983529160, 7773471901400, 8376395237080, 8872983529176],
  #[6098929181832, 6648684995720, 7198440809608, 7774008771720, 8323764585608, 8512644, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7774008772280, 8323764586168, 8926151050936, 7774008772296, 8323764586184, 8926151050952, 7774008772312, 8323764586200, 8926151050968],
  #[129, 129, 129, 129, 129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773745090744, 8322947256504, 8872703070392, 7765338801864, 8315094615752, 8864850429640, 7765338801880, 8315094615768, 8864850429656],
  #[129, 129, 129, 129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765338818232, 8315094632120, 8864850446008, 7773745090760, 8322947256520, 8872703070408, 7765338818264, 8315094632152, 8864850446040],
  #[129, 129, 129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7765338834616, 8315094648504, 8864850462392, 7765338834632, 8315094648520, 8864850462408, 7773745090776, 8322947256536, 8872703070424],
  #[129, 129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7843248342712, 8322708145848, 8872463959736, 7843248342728, 8322708145864, 8872463959752, 7843248342744, 8322708145880, 8872463959768],
  #[129, 145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7773489202872, 8393004156600, 8873000830648, 7773489202888, 8393004156616, 8873000830664, 7773489202904, 8393004156632, 8873000830680],
  #[145, 145, 145, 145, 145, 145, 161, 161, 161, 161, 161, 161, 7774026073784, 8323781887672, 8942759970488, 7774026073800, 8323781887688, 8942759970504, 7774026073816, 8323781887704, 8942759970520],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[161, 161, 161, 161, 161, 161, 161, 161, 161],
  #[7937204, 8461492, 7895912548040, 8647219529416, 9214155212488, 7895912548056, 8647219529432, 9214155212504],
  #[8462004, 8080301147848, 8445668361928, 9214172513992, 8080301147864, 8445668361944, 9214172514008],
  #[8080318449352, 8647254132424, 8995424175816, 8080318449368, 8647254132440, 8995424175832],
  #[7937220, 8461508, 7913629288152, 8647219545816, 9214155228888],
  #[8462020, 8080301164248, 8463385102040, 9214172530392],
  #[8080318465752, 8647254148824, 9013140915928],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern1

namespace Pattern2

def rows : Array Nat := #[0, 17732923532771328, 17732923532771328, 0, 31267361914880, 31267361914880, 3350074490880, 3350074490880, 3350074490880, 246290604621824, 0, 0, 7516192768, 0, 0, 134217728, 134217728, 134217728, 0, 0, 0, 0, 0, 0, 0, 0, 0, 229376, 0, 0, 4096, 4096, 4096, 0, 448, 448, 48, 48, 48, 0, 448, 448, 48, 48, 48, 512, 512, 512, 6, 6, 6, 6, 6, 6]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 131074, 786434, 7340034, 131076, 8388612, 16777220, 25165832, 262152, 524296, 1048592, 2097168, 4194320, 288, 4160, 8256, 16512, 32896, 65664, 2560, 3072]

def witnesses : Array (Array Nat) := #[
  #[139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859],
  #[5280340, 6148692, 6909545452120, 7476481135192, 8043953689176, 8610889372248, 9177825055320, 4692940685928, 5042963743336, 5916171256424, 6098891915880, 205923, 222819, 7765339226728, 8315095040616, 8864850854504, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6447367193736, 6648628921480, 7198384735368, 7765320418440, 8315076232328, 8864832046216, 192147, 6655910627992, 7205112793752, 7773709945496, 8322912111256, 8872667925144, 192675, 6648628921512, 7198384735400, 7765320418472, 8315076232360, 8864832046248, 7765320429240, 8315076243128, 8864832057016, 0, 0, 0, 0, 0, 0],
  #[6165588, 6909545452632, 7476481135704, 8043953689688, 8610889372760, 9177825055832, 4692957463144, 5349252874856, 5592719557224, 6098892440168, 205923, 222819, 7765339751016, 8315095564904, 8864851378792, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6465083933832, 6648628937864, 7198384751752, 7765320434824, 8315076248712, 8864832062600, 192147, 6648628937880, 7198384751768, 7765320434840, 8315076248728, 8864832062616, 192675, 6655910628008, 7205112793768, 7773709945512, 8322912111272, 8872667925160, 7765320446136, 8315076260024, 8864832073912, 0, 0, 0, 0, 0, 0],
  #[6346324, 6870612, 8043953706584, 8610889389656, 9177825072728, 4692974764648, 4982218244712, 5531974058600, 177, 205923, 222819, 7765357052520, 8315112866408, 8864868680296, 113, 113, 113, 113, 113, 113, 113, 113, 113, 177, 6654599365768, 7204355179656, 7765357060744, 8315112874632, 8864868688520, 192147, 6654599365784, 7204355179672, 7765320461976, 8315076275864, 8864832089752, 192675, 6654599365800, 7204355179688, 7765320462504, 8315076276392, 8864832090280, 177, 177, 177, 7765320451784, 8315076265672, 8864832079560, 7765320451800, 8315076265688, 8864832079576],
  #[6871124, 8043953707096, 8610889390168, 9177825073240, 4692991541864, 4982218769000, 5531974582888, 6098873164904, 205923, 222819, 7765357576808, 8315113390696, 8864869204584, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6105380422792, 6382212, 7204892050568, 7765357585032, 8315113398920, 8864869212808, 192147, 6683507748504, 7204892050584, 0, 0, 0, 192675, 6683507749032, 7204892050600, 0, 0, 0, 7765320468152, 8315076282040, 8864832095928, 7773709945544, 8322912111304, 8872667925192, 7765320468184, 8315076282072, 8864832095960],
  #[8043953707608, 8610889390680, 9177825073752, 4693008319080, 4982219293288, 5531975107176, 6098873181800, 205923, 222819, 7765358101096, 8315113914984, 8864869728872, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6105917293704, 6655673107592, 6906500, 7765358109320, 8315113923208, 8864869737096, 192147, 6655673107608, 7233263562392, 0, 0, 0, 192675, 6655673107624, 7233263562920, 0, 0, 0, 7765320484536, 8315076298424, 8864832112312, 7765320484552, 8315076298440, 8864832112328, 7773709945560, 8322912111320, 8872667925208],
  #[7937108, 8461396, 4693025620584, 4982236594792, 5531992408680, 6098928091752, 205923, 222819, 7791742812776, 8611215524456, 9178151207528, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6098928099976, 6648683913864, 7198439727752, 7430788, 8322657289352, 8872413103240, 192147, 0, 0, 7783019376280, 8322657289368, 8872413103256, 192675, 0, 0, 7783019376808, 8322657289384, 8872413103272, 7791742813880, 8322657289912, 8872413103800, 7791742813896, 8322657289928, 8872413103816, 7791742813912, 8322657289944, 8872413103832],
  #[8461908, 4693042397800, 4982237119080, 5531992932968, 6098928616040, 205923, 222819, 8044297142888, 8341498626664, 9178168509032, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6098928624264, 6648684438152, 7198440252040, 7773438346376, 7955076, 8872949974152, 192147, 0, 0, 7773438346392, 8332775190168, 8872949974168, 192675, 0, 0, 7773438346408, 8332775190696, 8872949974184, 7773438346936, 8341498627768, 8872949974712, 7773438346952, 8341498627784, 8872949974728, 7773438346968, 8341498627800, 8872949974744],
  #[4693059175016, 4982237643368, 5531993457256, 6098929140328, 205923, 222819, 8044314444392, 8611250127464, 8891254440552, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6098929148552, 6648684962440, 7198440776328, 7773975217288, 8323731031176, 8479364, 192147, 0, 0, 7773975217304, 8323731031192, 8882531004056, 192675, 0, 0, 7773975217320, 8323731031208, 8882531004584, 7773975217848, 8323731031736, 8891254441656, 7773975217864, 8323731031752, 8891254441672, 7773975217880, 8323731031768, 8891254441688],
  #[97, 97, 97, 205923, 222819, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6447316356232, 6589572, 7130244, 7773709945992, 8322912111752, 8872667925640, 192147, 6648629429400, 7198385243288, 7765320926360, 8315076740248, 8864832554136, 192675, 6648629429416, 7198385243304, 7765320926376, 8315076740264, 8864832554152, 0, 0, 0, 7765338727624, 8315094541512, 8864850355400, 7765338728152, 8315094542040, 8864850355928],
  #[97, 97, 205923, 222819, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6447383970952, 6648629445768, 7198385259656, 7765320942728, 8315076756616, 8864832570504, 192147, 6589588, 7130260, 7773709946008, 8322912111768, 8872667925656, 192675, 6648629445800, 7198385259688, 7765320942760, 8315076756648, 8864832570536, 7765320953528, 8315076767416, 8864832581304, 7765339251912, 8315095065800, 8864850879688, 7765339252440, 8315095066328, 8864850880216],
  #[97, 205923, 222819, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 6465100711048, 6648629462152, 7198385276040, 7765320959112, 8315076773000, 8864832586888, 192147, 6648629462168, 7198385276056, 7765320959128, 8315076773016, 8864832586904, 192675, 6589604, 7130276, 7773709946024, 8322912111784, 8872667925672, 7765320970424, 8315076784312, 8864832598200, 7765339776200, 8315095590088, 8864851403976, 7765339776728, 8315095590616, 8864851404504],
  #[205923, 222819, 97, 97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 177, 6654616142984, 7204371956872, 0, 0, 0, 192147, 6654616143000, 7204371956888, 7765320986264, 8315076800152, 8864832614040, 192675, 6654616143016, 7204371956904, 7765320986792, 8315076800680, 8864832614568, 177, 177, 177, 7765320976072, 8315076789960, 8864832603848, 7765320976088, 8315076789976, 8864832603864],
  #[205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923, 205923],
  #[222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819, 222819],
  #[97, 97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 0, 6909765616776, 7476701299848, 7809527186568, 8322674066568, 8872429880456, 192147, 6909765616792, 7476701299864, 7809527186584, 8322674066584, 8872429880472, 192675, 6909765616808, 7476701299880, 7809527186600, 8322674066600, 8872429880488, 7800198688440, 8322674067128, 8872429881016, 7447748, 8322674067144, 8872429881032, 7448276, 8322674067160, 8872429881048],
  #[97, 113, 113, 113, 113, 113, 113, 113, 113, 113, 0, 6909782393992, 7476718077064, 7773455123592, 8359283000456, 8872966751368, 192147, 6909782394008, 7476718077080, 7773455123608, 8359283000472, 8872966751384, 192675, 6909782394024, 7476718077096, 7773455123624, 8359283000488, 8872966751400, 7773455124152, 8349954502328, 8872966751928, 7773455124168, 7972036, 8872966751944, 7773455124184, 7972564, 8872966751960],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 0, 6909799171208, 7476734854280, 7773991994504, 8323747808392, 8909038814344, 192147, 6909799171224, 7476734854296, 7773991994520, 8323747808408, 8909038814360, 192675, 6909799171240, 7476734854312, 7773991994536, 8323747808424, 8909038814376, 7773991995064, 8323747808952, 8899710316216, 7773991995080, 8323747808968, 8496324, 7773991995096, 8323747808984, 8496852],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113, 113],
  #[6346372, 6870660, 8043953706632, 8610889389704, 9177825072776, 192147, 6648647315096, 7198403128984, 7765357102232, 8315112916120, 8864868730008, 192675, 6648647315624, 7198403129512, 7765357102248, 8315112916136, 8864868730024, 177, 177, 177, 7765338801864, 8315094615752, 8864850429640, 7765338801880, 8315094615768, 8864850429656],
  #[6871172, 8043953707144, 8610889390216, 9177825073288, 192147, 6743719937176, 7476772734104, 7765357626520, 8315113440408, 8864869254296, 192675, 6743719937192, 7476772734120, 7765357626536, 8315113440424, 8864869254312, 7765338818232, 8315094632120, 8864850446008, 8043953688776, 8610889371848, 9177825054920, 7765338818264, 8315094632152, 8864850446040],
  #[8043953707656, 8610889390728, 9177825073800, 192147, 6909854352536, 7293475751064, 7765358150808, 8315113964696, 8864869778584, 192675, 6909854352552, 7293475751080, 7765358150824, 8315113964712, 8864869778600, 7765338834616, 8315094648504, 8864850462392, 7765338834632, 8315094648520, 8864850462408, 8043953688792, 8610889371864, 9177825054936],
  #[7937156, 8461444, 192147, 6648683955352, 7198439769240, 7843231564952, 8611215574168, 9178151257240, 192675, 6648683955368, 7198439769256, 7843231564968, 8611215574184, 9178151257256, 7843231565496, 8322708145848, 8872463959736, 7843231565512, 8322708145864, 8872463959752, 7843231565528, 8322708145880, 8872463959768],
  #[8461956, 192147, 6648684479640, 7198440293528, 8044297192600, 8392987378840, 9178168558744, 192675, 6648684479656, 7198440293544, 8044297192616, 8392987378856, 9178168558760, 7773489202872, 8392987379384, 8873000830648, 7773489202888, 8392987379400, 8873000830664, 7773489202904, 8392987379416, 8873000830680],
  #[192147, 6648685003928, 7198440817816, 8044314494104, 8611250177176, 8942743192728, 192675, 6648685003944, 7198440817832, 8044314494120, 8611250177192, 8942743192744, 7774026073784, 8323781887672, 8942743193272, 7774026073800, 8323781887688, 8942743193288, 7774026073816, 8323781887704, 8942743193304],
  #[192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147, 192147],
  #[6871188, 8043953707160, 8610889390232, 9177825073304, 192675, 6764222743720, 7476772750504, 7765357642920, 8315113456808, 8864869270696, 7765339342520, 8315095156408, 8864850970296, 8043953689288, 8610889372360, 9177825055432, 7765339342552, 8315095156440, 8864850970328],
  #[8043953707672, 8610889390744, 9177825073816, 192675, 6909854368936, 7313978557608, 7765358167208, 8315113981096, 8864869794984, 7765339358904, 8315095172792, 8864850986680, 7765339358920, 8315095172808, 8864850986696, 8043953689304, 8610889372376, 9177825055448],
  #[7937172, 8461460, 192675, 6648683971752, 7198439785640, 7863734371496, 8611215590568, 9178151273640, 7499444, 8322724923064, 8872480736952, 7852454495944, 8322724923080, 8872480736968, 7852454495960, 8322724923096, 8872480736984],
  #[8461972, 192675, 6648684496040, 7198440309928, 8044297209000, 8413490185384, 9178168575144, 7773505980088, 8023732, 8873017607864, 7773505980104, 8402210309832, 8873017607880, 7773505980120, 8402210309848, 8873017607896],
  #[192675, 6648685020328, 7198440834216, 8044314510504, 8611250193576, 8963245999272, 7774042851000, 8323798664888, 8548020, 7774042851016, 8323798664904, 8951966123720, 7774042851032, 8323798664920, 8951966123736],
  #[192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675, 192675],
  #[6871204, 8043953707176, 8610889390248, 9177825073320, 7765339866808, 8315095680696, 8864851494584, 8043953689800, 8610889372872, 9177825055944, 7765339866840, 8315095680728, 8864851494616],
  #[8043953707688, 8610889390760, 9177825073832, 7765339883192, 8315095697080, 8864851510968, 7765339883208, 8315095697096, 8864851510984, 8043953689816, 8610889372888, 9177825055960],
  #[7937188, 8461476, 7516340, 8322741700280, 8872497514168, 7869617063624, 8322741700296, 8872497514184, 7869617063640, 8322741700312, 8872497514200],
  #[8461988, 7773522757304, 8040628, 8873034385080, 7773522757320, 8419372877512, 8873034385096, 7773522757336, 8419372877528, 8873034385112],
  #[7774059628216, 8323815442104, 8564916, 7774059628232, 8323815442120, 8969128691400, 7774059628248, 8323815442136, 8969128691416],
  #[177, 177, 7898060031688, 8611215623880, 9178151306952, 7898060031704, 8611215623896, 9178151306968],
  #[177, 8044297242312, 8447815845576, 9178168608456, 8044297242328, 8447815845592, 9178168608472],
  #[8044314543816, 8611250226888, 8997571659464, 8044314543832, 8611250226904, 8997571659480],
  #[7937220, 8461508, 7912504690392, 8611215640280, 9178151323352],
  #[8462020, 8044297258712, 8462260504280, 9178168624856],
  #[8044314560216, 8611250243288, 9012016318168],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern2

namespace Pattern3

def rows : Array Nat := #[246290604621824, 0, 0, 7516192768, 0, 0, 134217728, 134217728, 134217728, 0, 0, 17732923532771328, 0, 30786325577728, 30786325577728, 3298534883328, 3298534883328, 3298534883328, 0, 0, 17732923532771328, 0, 30786325577728, 30786325577728, 3298534883328, 3298534883328, 3298534883328, 448, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 117669888, 117669888, 12607488, 12607488, 12607488, 1, 1, 1, 1050624, 1050624, 1050624, 1050624, 1050624, 1050624]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 131074, 8388610, 16777218, 786436, 7340036, 131076, 25165832, 262152, 524296, 1048592, 2097168, 4194320, 1056, 4352, 8448, 16896, 33280, 66048, 2112, 2176]

def witnesses : Array (Array Nat) := #[
  #[145, 172627, 6445688983640, 6590548, 7131220, 7773711011928, 8322913177688, 8872668991576, 129, 145, 5792435536488, 192099, 6648647205480, 7198403019368, 7765338702440, 8315094516328, 8864850330216, 129, 145, 5792435536504, 192627, 6648647205496, 7198403019384, 7765338702456, 8315094516344, 8864850330232, 129, 205955, 222851, 129, 129, 129, 145, 145, 145, 145, 145, 145, 6098873091240, 6910686790824, 7477622473896, 7765320402088, 8315076215976, 8864832029864, 0, 0, 0, 7765320410312, 8315076224200, 8864832038088, 7765320410840, 8315076224728, 8864832038616],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627, 172627],
  #[6346324, 6870612, 8045044225624, 8611979908696, 9178915591768, 4432462430824, 145, 5792486392424, 192099, 6648628964968, 7198384778856, 7765357052520, 8315112866408, 8864868680296, 4432462430840, 145, 5792486392440, 192627, 6648628965496, 7198384779384, 7765357052536, 8315112866424, 8864868680312, 177, 205955, 222851, 0, 0, 0, 145, 145, 145, 145, 145, 145, 177, 6654599365800, 7204355179688, 7765357060776, 8315112874664, 8864868688552, 177, 177, 177, 7765320451784, 8315076265672, 8864832079560, 7765320451800, 8315076265688, 8864832079576],
  #[6871124, 8045044226136, 8611979909208, 9178915592280, 4432462955112, 145, 5792503169640, 192099, 6692264739432, 7477846426216, 7765357576808, 8315113390696, 8864869204584, 4432462955128, 145, 5792503169656, 192627, 6692264739448, 7477846426232, 7765357576824, 8315113390712, 8864869204600, 6105380422792, 205955, 222851, 7765320475784, 8315076289672, 8864832103560, 145, 145, 145, 145, 145, 145, 6105380422824, 6382244, 7204892050600, 7765357585064, 8315113398952, 8864869212840, 7765320468152, 8315076282040, 8864832095928, 8045044189896, 8611979872968, 9178915556040, 7765320468184, 8315076282072, 8864832095960],
  #[8045044226648, 8611979909720, 9178915592792, 4432463479400, 145, 5792519946856, 192099, 6910928044648, 7242020553320, 7765358101096, 8315113914984, 8864869728872, 4432463479416, 145, 5792519946872, 192627, 6910928044664, 7242020553336, 7765358101112, 8315113915000, 8864869728888, 6105917293704, 205955, 222851, 7765320492680, 8315076306568, 8864832120456, 145, 145, 145, 145, 145, 145, 6105917293736, 6655673107624, 6906532, 7765358109352, 8315113923240, 8864869737128, 7765320484536, 8315076298424, 8864832112312, 7765320484552, 8315076298440, 8864832112328, 8045044189912, 8611979872984, 9178915556056],
  #[7937108, 8461396, 4432480780904, 145, 5792537248360, 192099, 6648683905640, 7198439719528, 7791776367208, 8612289266280, 9179224949352, 4432480780920, 145, 5792537248376, 192627, 6648683905656, 7198439719544, 7791776367224, 8612289266296, 9179224949368, 0, 205955, 222851, 7783019390088, 8322657289352, 8872413103240, 145, 145, 145, 145, 145, 145, 6098928100008, 6648683913896, 7198439727784, 7430820, 8322657289384, 8872413103272, 7791776368312, 8322657289912, 8872413103800, 7791776368328, 8322657289928, 8872413103816, 7791776368344, 8322657289944, 8872413103832],
  #[8461908, 4432481305192, 145, 5792554025576, 192099, 6648684429928, 7198440243816, 8045370884712, 8341532181096, 9179242250856, 4432481305208, 145, 5792554025592, 192627, 6648684429944, 7198440243832, 8045370884728, 8341532181112, 9179242250872, 0, 205955, 222851, 7773438346376, 8332775203976, 8872949974152, 145, 145, 145, 145, 145, 145, 6098928624296, 6648684438184, 7198440252072, 7773438346408, 7955108, 8872949974184, 7773438346936, 8341532182200, 8872949974712, 7773438346952, 8341532182216, 8872949974728, 7773438346968, 8341532182232, 8872949974744],
  #[4432481829480, 145, 5792570802792, 192099, 6648684954216, 7198440768104, 8045388186216, 8612323869288, 8891287994984, 4432481829496, 145, 5792570802808, 192627, 6648684954232, 7198440768120, 8045388186232, 8612323869304, 8891287995000, 0, 205955, 222851, 7773975217288, 8323731031176, 8882531017864, 145, 145, 145, 145, 145, 145, 6098929148584, 6648684962472, 7198440776360, 7773975217320, 8323731031208, 8479396, 7773975217848, 8323731031736, 8891287996088, 7773975217864, 8323731031752, 8891287996104, 7773975217880, 8323731031768, 8891287996120],
  #[145, 5279844, 192099, 6590564, 7131236, 7773711011944, 8322913177704, 8872668991592, 129, 145, 5536325759096, 192627, 6648647221880, 7198403035768, 7765338718840, 8315094532728, 8864850346616, 129, 205955, 222851, 129, 129, 129, 145, 145, 145, 145, 145, 145, 6098873615528, 6910703568040, 7477639251112, 7765320926376, 8315076740264, 8864832554152, 7765338730168, 8315094544056, 8864850357944, 7765320934600, 8315076748488, 8864832562376, 7765320935128, 8315076749016, 8864832562904],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[192099, 6655911695464, 7205113861224, 7773711012968, 8322913178728, 8872668992616, 4437887873144, 145, 5613171507832, 192627, 6648648270456, 7198404084344, 7765339767416, 8315095581304, 8864851395192, 6098873648264, 205955, 222851, 7765320959112, 8315076773000, 8864832586888, 145, 145, 145, 145, 145, 145, 6147236, 6910635953320, 7477571636392, 8045044190376, 8611979873448, 9178915556520, 7765339778744, 8315095592632, 8864851406520, 0, 0, 0, 0, 0, 0],
  #[192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099, 192099],
  #[6871140, 8045044226152, 8611979909224, 9178915592296, 4432462971512, 145, 5531974599288, 192627, 6712683135608, 7477846442616, 7765357593208, 8315113407096, 8864869220984, 6105397200008, 205955, 222851, 7765321000072, 8315076813960, 8864832627848, 145, 145, 145, 145, 145, 145, 6105397200040, 6712683136168, 7204908827816, 0, 0, 0, 7765320992440, 8315076806328, 8864832620216, 8045044190408, 8611979873480, 9178915556552, 7765320992472, 8315076806360, 8864832620248],
  #[8045044226664, 8611979909736, 9178915592808, 4432463495800, 145, 5531975123576, 192627, 6910928061048, 7262438949496, 7765358117496, 8315113931384, 8864869745272, 6105934070920, 205955, 222851, 7765321016968, 8315076830856, 8864832644744, 145, 145, 145, 145, 145, 145, 6105934070952, 6655689884840, 7262438950056, 0, 0, 0, 7765321008824, 8315076822712, 8864832636600, 7765321008840, 8315076822728, 8864832636616, 8045044190424, 8611979873496, 9178915556568],
  #[7937124, 8461412, 4432480797304, 145, 5531992425080, 192627, 6648683922040, 7198439735928, 7812194763384, 8612289282680, 9179224965752, 6445909148808, 205955, 222851, 7812194763912, 8322674066568, 8872429880456, 145, 145, 145, 145, 145, 145, 6445909148840, 0, 0, 7812194763944, 8322674066600, 8872429880488, 7450292, 8322674067128, 8872429881016, 7800327685832, 8322674067144, 8872429881032, 7800327685848, 8322674067160, 8872429881048],
  #[8461924, 4432481321592, 145, 5531992949368, 192627, 6648684446328, 7198440260216, 8045370901112, 8361950577272, 9179242267256, 6445925926024, 205955, 222851, 7773455123592, 8361950577800, 8872966751368, 145, 145, 145, 145, 145, 145, 6445925926056, 0, 0, 7773455123624, 8361950577832, 8872966751400, 7773455124152, 7974580, 8872966751928, 7773455124168, 8350083499720, 8872966751944, 7773455124184, 8350083499736, 8872966751960],
  #[4432481845880, 145, 5531993473656, 192627, 6648684970616, 7198440784504, 8045388202616, 8612323885688, 8911706391160, 6445942703240, 205955, 222851, 7773991994504, 8323747808392, 8911706391688, 145, 145, 145, 145, 145, 145, 6445942703272, 0, 0, 7773991994536, 8323747808424, 8911706391720, 7773991995064, 8323747808952, 8498868, 7773991995080, 8323747808968, 8899839313608, 7773991995096, 8323747808984, 8899839313624],
  #[145, 5279860, 192627, 6590580, 7131252, 7773711011960, 8322913177720, 8872668991608, 129, 205955, 222851, 129, 129, 129, 145, 145, 145, 145, 145, 145, 6098874139816, 6910720345256, 7477656028328, 7765321450664, 8315077264552, 8864833078440, 7765338747064, 8315094560952, 8864850374840, 7765321458888, 8315077272776, 8864833086664, 7765321459416, 8315077273304, 8864833087192],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[192627, 6655911695480, 7205113861240, 7773711012984, 8322913178744, 8872668992632, 6098874172552, 205955, 222851, 7765321483400, 8315077297288, 8864833111176, 145, 145, 145, 145, 145, 145, 6164132, 6910635953832, 7477571636904, 8045044190888, 8611979873960, 9178915557032, 7765339795640, 8315095609528, 8864851423416, 0, 0, 0, 0, 0, 0],
  #[192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627, 192627],
  #[6871156, 8045044226168, 8611979909240, 9178915592312, 6105413977224, 205955, 222851, 7765321524360, 8315077338248, 8864833152136, 145, 145, 145, 145, 145, 145, 6105413977256, 6730399876264, 7204925605032, 0, 0, 0, 7765321516728, 8315077330616, 8864833144504, 8045044190920, 8611979873992, 9178915557064, 7765321516760, 8315077330648, 8864833144536],
  #[8045044226680, 8611979909752, 9178915592824, 6105950848136, 205955, 222851, 7765321541256, 8315077355144, 8864833169032, 145, 145, 145, 145, 145, 145, 6105950848168, 6655706662056, 7280155690152, 0, 0, 0, 7765321533112, 8315077347000, 8864833160888, 7765321533128, 8315077347016, 8864833160904, 8045044190936, 8611979874008, 9178915557080],
  #[7937140, 8461428, 6463625888904, 205955, 222851, 7829911504008, 8322690843784, 8872446657672, 145, 145, 145, 145, 145, 145, 6463625888936, 0, 0, 7829911504040, 8322690843816, 8872446657704, 7467188, 8322690844344, 8872446658232, 7817490253512, 8322690844360, 8872446658248, 7817490253528, 8322690844376, 8872446658264],
  #[8461940, 6463642666120, 205955, 222851, 7773471900808, 8379667317896, 8872983528584, 145, 145, 145, 145, 145, 145, 6463642666152, 0, 0, 7773471900840, 8379667317928, 8872983528616, 7773471901368, 7991476, 8872983529144, 7773471901384, 8367246067400, 8872983529160, 7773471901400, 8367246067416, 8872983529176],
  #[6463659443336, 205955, 222851, 7774008771720, 8323764585608, 8929423131784, 145, 145, 145, 145, 145, 145, 6463659443368, 0, 0, 7774008771752, 8323764585640, 8929423131816, 7774008772280, 8323764586168, 8515764, 7774008772296, 8323764586184, 8917001881288, 7774008772312, 8323764586200, 8917001881304],
  #[205955, 222851, 129, 129, 129, 145, 145, 145, 145, 145, 145, 177, 6910788502696, 7477724185768, 7765357102248, 8315112916136, 8864868730024, 177, 177, 177, 7765338801864, 8315094615752, 8864850429640, 7765338801880, 8315094615768, 8864850429656],
  #[205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955, 205955],
  #[222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851, 222851],
  #[129, 129, 145, 145, 145, 145, 145, 145, 6098928141480, 6910839358632, 7477775041704, 7843886924968, 8612289316008, 9179224999080, 7835094724280, 8322708145848, 8872463959736, 7480516, 8322708145864, 8872463959752, 7481044, 8322708145880, 8872463959768],
  #[129, 145, 145, 145, 145, 145, 145, 6098928665768, 6910856135848, 7477791818920, 8045370934440, 8393642738856, 9179242300584, 7773489202872, 8384850538168, 8873000830648, 7773489202888, 8004804, 8873000830664, 7773489202904, 8005332, 8873000830680],
  #[145, 145, 145, 145, 145, 145, 6098929190056, 6910872913064, 7477808596136, 8045388235944, 8612323919016, 8943398552744, 7774026073784, 8323781887672, 8934606352056, 7774026073800, 8323781887688, 8529092, 7774026073816, 8323781887704, 8529620],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145, 145],
  #[6346404, 6870692, 8045044225704, 8611979908776, 9178915591848, 177, 177, 177, 7765339850440, 8315095664328, 8864851478216, 7765339850456, 8315095664344, 8864851478232],
  #[6871204, 8045044226216, 8611979909288, 9178915592360, 7765339866808, 8315095680696, 8864851494584, 7773711013064, 8322913178824, 8872668992712, 7765339866840, 8315095680728, 8864851494616],
  #[8045044226728, 8611979909800, 9178915592872, 7765339883192, 8315095697080, 8864851510968, 7765339883208, 8315095697096, 8864851510984, 7773711013080, 8322913178840, 8872668992728],
  #[7937188, 8461476, 7877591303864, 8322741700280, 8872497514168, 7877591303880, 8322741700296, 8872497514184, 7877591303896, 8322741700312, 8872497514200],
  #[8461988, 7773522757304, 8427347117752, 8873034385080, 7773522757320, 8427347117768, 8873034385096, 7773522757336, 8427347117784, 8873034385112],
  #[7774059628216, 8323815442104, 8977102931640, 7774059628232, 8323815442120, 8977102931656, 7774059628248, 8323815442136, 8977102931672],
  #[177, 177, 7898009175752, 8612289365704, 9179225048776, 7898009175768, 8612289365720, 9179225048792],
  #[177, 8045370984136, 8447764989640, 9179242350280, 8045370984152, 8447764989656, 9179242350296],
  #[8045388285640, 8612323968712, 8997520803528, 8045388285656, 8612323968728, 8997520803544],
  #[7937220, 8461508, 7912538769112, 8612289382104, 9179225065176],
  #[8462020, 8045371000536, 8462294583000, 9179242366680],
  #[8045388302040, 8612323985112, 9012050396888],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern3

namespace Pattern4

def rows : Array Nat := #[0, 246290604621824, 246290604621824, 31267361914880, 0, 0, 558345748480, 558345748480, 558345748480, 1970324836974592, 0, 0, 0, 7516192768, 0, 268435456, 268435456, 268435456, 1970324836974592, 0, 0, 0, 7516192768, 0, 268435456, 268435456, 268435456, 0, 117669888, 0, 4202496, 4202496, 4202496, 448, 0, 0, 8, 8, 8, 448, 0, 0, 8, 8, 8, 6, 6, 6, 262656, 262656, 262656, 0, 0, 0]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 131074, 262146, 524290, 131076, 1048580, 2097156, 786440, 3145736, 29360136, 4194320, 8388624, 16777232, 288, 2112, 2176, 4608, 5120, 24576, 40960, 73728]

def witnesses : Array (Array Nat) := #[
  #[139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859, 139859],
  #[5280340, 6359789638232, 6623828, 209, 8081568207448, 8648503890520, 9215439573592, 4692940685928, 5042963743336, 5865118188136, 189539, 6648647729768, 209, 7765339226728, 8315095040616, 8864850854504, 4692940685944, 5042963743352, 5865118188152, 190067, 6648647729784, 209, 7765339226744, 8315095040632, 8864850854520, 6098873107592, 6945583400072, 209, 7765320418440, 8315076232328, 8864832046216, 6098891590296, 206995, 209, 8081568189080, 8648503872152, 9215439555224, 6098873107624, 207523, 209, 7765320418472, 8315076232360, 8864832046248, 0, 0, 0, 7765320427720, 8315076241608, 8864832055496, 209, 209, 209],
  #[6359789638744, 6640724, 209, 8081568207960, 8648503891032, 9215439574104, 4692957463144, 5298199806568, 5592719557224, 189539, 6648648254056, 209, 7765339751016, 8315095564904, 8864851378792, 4692957463160, 5298199806584, 5592719557240, 190067, 6648648254072, 209, 7765339751032, 8315095564920, 8864851378808, 6098873123976, 6963300140168, 209, 7765320434824, 8315076248712, 8864832062600, 6098873123992, 206995, 209, 7765320434840, 8315076248728, 8864832062616, 6098891590312, 207523, 209, 8081568189096, 8648503872168, 9215439555240, 0, 0, 0, 7765320444616, 8315076258504, 8864832072392, 209, 209, 209],
  #[6346324, 209, 7773746681432, 8322948847192, 8872704661080, 4692974764648, 4982218244712, 5531974058600, 189539, 6648628962408, 209, 7765357052520, 8315112866408, 8864868680296, 4692974764664, 4982218244728, 5531974058616, 190067, 6648628962936, 209, 7765357052536, 8315112866424, 8864868680312, 177, 6654599365768, 209, 7765357060744, 8315112874632, 8864868688520, 177, 206995, 209, 0, 0, 0, 177, 207523, 209, 0, 0, 0, 177, 177, 177, 7765320451784, 8315076265672, 8864832079560, 209, 209, 209],
  #[209, 7773746681944, 8322948847704, 8872704661592, 4692991541864, 4982218769000, 5531974582888, 189539, 193, 209, 7765357576808, 8315113390696, 8864869204584, 4692991541880, 4982218769016, 5531974582904, 190067, 193, 209, 7765357576824, 8315113390712, 8864869204600, 6105380422792, 193, 209, 7765357585032, 8315113398920, 8864869212808, 6105380422808, 206995, 209, 7765320476824, 8315076290712, 8864832104600, 6105380422824, 207523, 209, 7765320477352, 8315076291240, 8864832105128, 7765320468152, 8315076282040, 8864832095928, 193, 193, 193, 209, 209, 209],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937108, 8461396, 4693025620584, 4982236594792, 5531992408680, 189539, 6648683905640, 209, 7791742812776, 8648830042728, 9215765725800, 4693025620600, 4982236594808, 5531992408696, 190067, 6648683905656, 209, 7791742812792, 8648830042744, 9215765725816, 6098928099976, 6648683913864, 209, 7430788, 8322657289352, 8872413103240, 0, 206995, 209, 7783019391128, 8322657289368, 8872413103256, 0, 207523, 209, 7783019391656, 8322657289384, 8872413103272, 7791742813880, 8322657289912, 8872413103800, 7791742813896, 8322657289928, 8872413103816, 209, 209, 209],
  #[8461908, 4693042397800, 4982237119080, 5531992932968, 189539, 6648684429928, 209, 8081911661160, 8341498626664, 9215783027304, 4693042397816, 4982237119096, 5531992932984, 190067, 6648684429944, 209, 8081911661176, 8341498626680, 9215783027320, 6098928624264, 6648684438152, 209, 7773438346376, 7955076, 8872949974152, 0, 206995, 209, 7773438346392, 8332775205016, 8872949974168, 0, 207523, 209, 7773438346408, 8332775205544, 8872949974184, 7773438346936, 8341498627768, 8872949974712, 7773438346952, 8341498627784, 8872949974728, 209, 209, 209],
  #[4693059175016, 4982237643368, 5531993457256, 189539, 6648684954216, 209, 8081928962664, 8648864645736, 8891254440552, 4693059175032, 4982237643384, 5531993457272, 190067, 6648684954232, 209, 8081928962680, 8648864645752, 8891254440568, 6098929148552, 6648684962440, 209, 7773975217288, 8323731031176, 8479364, 0, 206995, 209, 7773975217304, 8323731031192, 8882531018904, 0, 207523, 209, 7773975217320, 8323731031208, 8882531019432, 7773975217848, 8323731031736, 8891254441656, 7773975217864, 8323731031752, 8891254441672, 209, 209, 209],
  #[4755556, 5279844, 189539, 6648629055592, 209, 8081568206952, 8648503890024, 9215439573096, 4510975525496, 4986567321208, 5536323135096, 190067, 6648647221880, 209, 7765338718840, 8315094532728, 8864850346616, 6065284, 6945532562568, 209, 8081568189576, 8648503872648, 9215439555720, 6098873615512, 206995, 209, 7765320926360, 8315076740248, 8864832554136, 6098873615528, 207523, 209, 7765320926376, 8315076740264, 8864832554152, 7765338727608, 8315094541496, 8864850355384, 0, 0, 0, 209, 209, 209],
  #[5280356, 189539, 6623844, 209, 8081568207464, 8648503890536, 9215439573608, 4437348378232, 5060731339384, 5865118204536, 190067, 6648647746168, 209, 7765339243128, 8315095057016, 8864850870904, 6098873631880, 6945600177288, 209, 7765320942728, 8315076756616, 8864832570504, 6065300, 206995, 209, 8081568189592, 8648503872664, 9215439555736, 6098873631912, 207523, 209, 7765320942760, 8315076756648, 8864832570536, 7765339251896, 8315095065784, 8864850879672, 7765320952008, 8315076765896, 8864832579784, 209, 209, 209],
  #[189539, 6640740, 209, 8081568207976, 8648503891048, 9215439574120, 4437885249144, 5298199822968, 5610487153272, 190067, 6648648270456, 209, 7765339767416, 8315095581304, 8864851395192, 6098873648264, 6963316917384, 209, 7765320959112, 8315076773000, 8864832586888, 6098873648280, 206995, 209, 7765320959128, 8315076773016, 8864832586904, 6065316, 207523, 209, 8081568189608, 8648503872680, 9215439555752, 7765339776184, 8315095590072, 8864851403960, 7765320968904, 8315076782792, 8864832596680, 209, 209, 209],
  #[189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539, 189539],
  #[209, 7773746681960, 8322948847720, 8872704661608, 4432462971512, 4982218785400, 5531974599288, 190067, 193, 209, 7765357593208, 8315113407096, 8864869220984, 6105397200008, 193, 209, 0, 0, 0, 6105397200024, 206995, 209, 7765321001112, 8315076815000, 8864832628888, 6105397200040, 207523, 209, 7765321001640, 8315076815528, 8864832629416, 7765320992440, 8315076806328, 8864832620216, 193, 193, 193, 209, 209, 209],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937124, 8461412, 4432480797304, 4982236611192, 5531992425080, 190067, 6648683922040, 209, 7809510408824, 8648830059128, 9215765742200, 6360009802888, 0, 209, 7809510409352, 8322674066568, 8872429880456, 6360009802904, 206995, 209, 7809510409368, 8322674066584, 8872429880472, 6360009802920, 207523, 209, 7809510409384, 8322674066600, 8872429880488, 7447732, 8322674067128, 8872429881016, 7800325064392, 8322674067144, 8872429881032, 209, 209, 209],
  #[8461924, 4432481321592, 4982237135480, 5531992949368, 190067, 6648684446328, 209, 8081911677560, 8359266222712, 9215783043704, 6360026580104, 0, 209, 7773455123592, 8359266223240, 8872966751368, 6360026580120, 206995, 209, 7773455123608, 8359266223256, 8872966751384, 6360026580136, 207523, 209, 7773455123624, 8359266223272, 8872966751400, 7773455124152, 7972020, 8872966751928, 7773455124168, 8350080878280, 8872966751944, 209, 209, 209],
  #[4432481845880, 4982237659768, 5531993473656, 190067, 6648684970616, 209, 8081928979064, 8648864662136, 8909022036600, 6360043357320, 0, 209, 7773991994504, 8323747808392, 8909022037128, 6360043357336, 206995, 209, 7773991994520, 8323747808408, 8909022037144, 6360043357352, 207523, 209, 7773991994536, 8323747808424, 8909022037160, 7773991995064, 8323747808952, 8496308, 7773991995080, 8323747808968, 8899836692168, 209, 209, 209],
  #[4755572, 5279860, 190067, 6648629055608, 209, 8081568206968, 8648503890040, 9215439573112, 6082180, 6945532563080, 209, 8081568190088, 8648503873160, 9215439556232, 6098874139800, 206995, 209, 7765321450648, 8315077264536, 8864833078424, 6098874139816, 207523, 209, 7765321450664, 8315077264552, 8864833078440, 7765338744504, 8315094558392, 8864850372280, 0, 0, 0, 209, 209, 209],
  #[5280372, 190067, 6623860, 209, 8081568207480, 8648503890552, 9215439573624, 6098874156168, 6945616954504, 209, 7765321467016, 8315077280904, 8864833094792, 6082196, 206995, 209, 8081568190104, 8648503873176, 9215439556248, 6098874156200, 207523, 209, 7765321467048, 8315077280936, 8864833094824, 7765339268792, 8315095082680, 8864850896568, 7765321476296, 8315077290184, 8864833104072, 209, 209, 209],
  #[190067, 6640756, 209, 8081568207992, 8648503891064, 9215439574136, 6098874172552, 6963333694600, 209, 7765321483400, 8315077297288, 8864833111176, 6098874172568, 206995, 209, 7765321483416, 8315077297304, 8864833111192, 6082212, 207523, 209, 8081568190120, 8648503873192, 9215439556264, 7765339793080, 8315095606968, 8864851420856, 7765321493192, 8315077307080, 8864833120968, 209, 209, 209],
  #[190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067, 190067],
  #[209, 7773746681976, 8322948847736, 8872704661624, 6105413977224, 193, 209, 0, 0, 0, 6105413977240, 206995, 209, 7765321525400, 8315077339288, 8864833153176, 6105413977256, 207523, 209, 7765321525928, 8315077339816, 8864833153704, 7765321516728, 8315077330616, 8864833144504, 193, 193, 193, 209, 209, 209],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937140, 8461428, 6377726542984, 0, 209, 7827227149448, 8322690843784, 8872446657672, 6377726543000, 206995, 209, 7827227149464, 8322690843800, 8872446657688, 6377726543016, 207523, 209, 7827227149480, 8322690843816, 8872446657704, 7464628, 8322690844344, 8872446658232, 7817487632072, 8322690844360, 8872446658248, 209, 209, 209],
  #[8461940, 6377743320200, 0, 209, 7773471900808, 8376982963336, 8872983528584, 6377743320216, 206995, 209, 7773471900824, 8376982963352, 8872983528600, 6377743320232, 207523, 209, 7773471900840, 8376982963368, 8872983528616, 7773471901368, 7988916, 8872983529144, 7773471901384, 8367243445960, 8872983529160, 209, 209, 209],
  #[6377760097416, 0, 209, 7774008771720, 8323764585608, 8926738777224, 6377760097432, 206995, 209, 7774008771736, 8323764585624, 8926738777240, 6377760097448, 207523, 209, 7774008771752, 8323764585640, 8926738777256, 7774008772280, 8323764586168, 8513204, 7774008772296, 8323764586184, 8916999259848, 209, 209, 209],
  #[6346372, 209, 7773746681480, 8322948847240, 8872704661128, 177, 206995, 209, 7765357102232, 8315112916120, 8864868730008, 177, 207523, 209, 7765357102248, 8315112916136, 8864868730024, 177, 177, 177, 7765338801864, 8315094615752, 8864850429640, 209, 209, 209],
  #[209, 7773746681992, 8322948847752, 8872704661640, 6098891516056, 206995, 209, 7765357626520, 8315113440408, 8864869254296, 6098891516584, 207523, 209, 7765357626536, 8315113440424, 8864869254312, 7765338818232, 8315094632120, 8864850446008, 193, 193, 193, 209, 209, 209],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937156, 8461444, 6098928141464, 206995, 209, 7843231564952, 8648830092440, 9215765775512, 6098928141480, 207523, 209, 7843231564968, 8648830092456, 9215765775528, 7843231565496, 8322708145848, 8872463959736, 7843231565512, 8322708145864, 8872463959752, 209, 209, 209],
  #[8461956, 6098928665752, 206995, 209, 8081911710872, 8392987378840, 9215783077016, 6098928665768, 207523, 209, 8081911710888, 8392987378856, 9215783077032, 7773489202872, 8392987379384, 8873000830648, 7773489202888, 8392987379400, 8873000830664, 209, 209, 209],
  #[6098929190040, 206995, 209, 8081929012376, 8648864695448, 8942743192728, 6098929190056, 207523, 209, 8081929012392, 8648864695464, 8942743192744, 7774026073784, 8323781887672, 8942743193272, 7774026073800, 8323781887688, 8942743193288, 209, 209, 209],
  #[206995, 209, 7773746681496, 8322948847256, 8872704661144, 177, 207523, 209, 7765357118632, 8315112932520, 8864868746408, 177, 177, 177, 7765339326152, 8315095140040, 8864850953928, 209, 209, 209],
  #[206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995, 206995],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937172, 8461460, 6098928157864, 207523, 209, 7862140535976, 8648830108840, 9215765791912, 7852452939448, 8322724923064, 8872480736952, 7497924, 8322724923080, 8872480736968, 209, 209, 209],
  #[8461972, 6098928682152, 207523, 209, 8081911727272, 8411896349864, 9215783093416, 7773505980088, 8402208753336, 8873017607864, 7773505980104, 8022212, 8873017607880, 209, 209, 209],
  #[6098929206440, 207523, 209, 8081929028776, 8648864711848, 8961652163752, 7774042851000, 8323798664888, 8951964567224, 7774042851016, 8323798664904, 8546500, 209, 209, 209],
  #[207523, 209, 7773746681512, 8322948847272, 8872704661160, 177, 177, 177, 7765339850440, 8315095664328, 8864851478216, 209, 209, 209],
  #[207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523, 207523],
  #[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209],
  #[7937188, 8461476, 7869615507128, 8322741700280, 8872497514168, 7514820, 8322741700296, 8872497514184, 209, 209, 209],
  #[8461988, 7773522757304, 8419371321016, 8873034385080, 7773522757320, 8039108, 8873034385096, 209, 209, 209],
  #[7774059628216, 8323815442104, 8969127134904, 7774059628232, 8323815442120, 8563396, 209, 209, 209],
  #[177, 177, 7895324821192, 8648830142152, 9215765825224, 209, 209, 209],
  #[177, 8081911760584, 8445080635080, 9215783126728, 209, 209, 209],
  #[8081929062088, 8648864745160, 8994836448968, 209, 209, 209],
  #[193, 193, 209, 209, 209],
  #[193, 209, 209, 209],
  #[209, 209, 209],
  #[209, 209],
  #[209],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern4

namespace Pattern5

def rows : Array Nat := #[35184372088832, 0, 0, 1086349312, 2101248, 2101248, 134217728, 0, 0, 0, 15199648742375424, 15199648742375424, 48, 26800595927048, 26800595927048, 0, 3350074490880, 3350074490880, 0, 15199648742375424, 15199648742375424, 48, 26800595927048, 26800595927048, 0, 3350074490880, 3350074490880, 64, 0, 0, 26800595927048, 4466765987840, 4466765987840, 0, 100859904, 100859904, 6442450944, 1086349312, 1086349312, 0, 100859904, 100859904, 6442450944, 1086349312, 1086349312, 1, 0, 0, 0, 1575936, 1575936, 0, 1575936, 1575936]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 393218, 8388610, 16777218, 1572868, 131076, 262148, 6291464, 524296, 1048584, 25165840, 2097168, 4194320, 544, 1056, 4352, 8448, 34816, 67584, 16448, 16512]

def witnesses : Array (Array Nat) := #[
  #[156243, 173139, 81, 81, 81, 81, 81, 81, 129, 5242679722600, 5809615405672, 6098891391592, 6648647205480, 7198403019368, 241251, 8315094516328, 8864850330216, 129, 5242679722616, 5809615405688, 6098891391608, 6648647205496, 7198403019384, 241779, 8315094516344, 8864850330232, 129, 206467, 223363, 129, 129, 129, 6098873091224, 6927866659992, 7494802343064, 7765320402072, 8315076215960, 8864832029848, 6098873091240, 6927866660008, 7494802343080, 7765320402088, 8315076215976, 8864832029864, 0, 256691, 273587, 7765320410824, 8315076224712, 8864832038600, 7765320411352, 8315076225240, 8864832039128],
  #[156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243, 156243],
  #[173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139, 173139],
  #[81, 81, 81, 81, 81, 4432462430824, 5242730578536, 5809666261608, 177, 0, 0, 241251, 8315112866408, 8864868680296, 4432462430840, 5242730578552, 5809666261624, 177, 0, 0, 241779, 8315112866424, 8864868680312, 177, 206467, 223363, 0, 8613104452744, 9180040135816, 177, 6654599365784, 7204355179672, 7765357060760, 8613104452760, 9180040135832, 177, 6654599365800, 7204355179688, 7765357061288, 8613104452776, 9180040135848, 177, 256691, 273587, 7765320451784, 8613104453320, 9180040136392, 7765320451800, 8613104453336, 9180040136408],
  #[81, 81, 81, 81, 4432462955112, 5242747355752, 5809683038824, 0, 6692247962216, 7495043072616, 241251, 8315113390696, 8864869204584, 4432462955128, 5242747355768, 5809683038840, 0, 6692247962232, 7495043072632, 241779, 8315113390712, 8864869204600, 6105380422792, 206467, 223363, 7765320476296, 8315076290184, 8864832104072, 6105380422808, 6382228, 7204892050584, 7765357585048, 8315113398936, 8864869212824, 6105380422824, 6382756, 7204892050600, 7765357585576, 8315113399464, 8864869213352, 7765320468152, 256691, 273587, 7765339425480, 8613070392008, 9180006075080, 7765320468184, 8315076282072, 8864832095960],
  #[81, 81, 81, 4432463479400, 5242764132968, 5809699816040, 0, 6928124691048, 7242003776104, 241251, 8315113914984, 8864869728872, 4432463479416, 5242764132984, 5809699816056, 0, 6928124691064, 7242003776120, 241779, 8315113915000, 8864869728888, 6105917293704, 206467, 223363, 7765320493192, 8315076307080, 8864832120968, 6105917293720, 6655673107608, 6906516, 7765358109336, 8315113923224, 8864869737112, 6105917293736, 6655673107624, 6907044, 7765358109864, 8315113923752, 8864869737640, 7765320484536, 256691, 273587, 7765320484552, 8315076298440, 8864832112328, 7765339425496, 8613070392024, 9180006075096],
  #[81, 81, 4432480780904, 5242781434472, 5809717117544, 6098928091752, 6648683905640, 7198439719528, 241251, 8315076324968, 8864832138856, 4432480780920, 5242781434488, 5809717117560, 6098928091768, 6648683905656, 7198439719544, 241779, 8315076325496, 8864832139384, 0, 206467, 223363, 225, 8322657289352, 8872413103240, 6098928099992, 6648683913880, 7198439727768, 225, 8322657289368, 8872413103256, 6098928100520, 6648683914408, 7198439728296, 225, 8322657289384, 8872413103272, 225, 256691, 273587, 225, 8322657289928, 8872413103816, 225, 8322657289944, 8872413103832],
  #[81, 4432481305192, 5242798211688, 5809733894760, 6098928616040, 6648684429928, 7198440243816, 241251, 8341515403880, 9180315992680, 4432481305208, 5242798211704, 5809733894776, 6098928616056, 6648684429944, 7198440243832, 241779, 8341515403896, 9180315992696, 6416228680840, 206467, 223363, 7773438346376, 8332775204488, 8872949974152, 6416228680856, 6648684438168, 7198440252056, 7773438346392, 7955092, 8872949974168, 6416228680872, 6648684438696, 7198440252584, 7773438346408, 7955620, 8872949974184, 7773438346936, 256691, 273587, 7773438346952, 8341515405000, 8872949974728, 7773438346968, 8341515405016, 8872949974744],
  #[4432481829480, 5242814988904, 5809750671976, 6098929140328, 6648684954216, 7198440768104, 241251, 8613397611112, 8891271217768, 4432481829496, 5242814988920, 5809750671992, 6098929140344, 6648684954232, 7198440768120, 241779, 8613397611128, 8891271217784, 6433945420936, 206467, 223363, 7773975217288, 8323731031176, 8882531018376, 6433945420952, 6648684962456, 7198440776344, 7773975217304, 8323731031192, 8479380, 6433945420968, 6648684962984, 7198440776872, 7773975217320, 8323731031208, 8479908, 7773975217848, 256691, 273587, 7773975217864, 8323731031752, 8891271218888, 7773975217880, 8323731031768, 8891271218904],
  #[4755556, 5279844, 6416211415144, 6606948, 7147620, 241251, 8613070409832, 9180006092904, 129, 4986569994360, 5536325808248, 6098891407992, 6648647221880, 7198403035768, 241779, 8315094532728, 8864850346616, 129, 206467, 223363, 129, 129, 129, 6098873615512, 6927883437208, 7494819120280, 7765320926360, 8315076740248, 8864832554136, 6098873615528, 6927883437224, 7494819120296, 7765320926376, 8315076740264, 8864832554152, 8095074879160, 256691, 273587, 8095074879176, 8315076749000, 8864832562888, 8095074879192, 8315076749528, 8864832563416],
  #[5280356, 6416211415656, 6655928472168, 7205130637928, 241251, 8613070410344, 9180006093416, 4437351051384, 5063466549880, 5809770168952, 6098891932280, 6648647746168, 7198403560056, 241779, 8315095057016, 8864850870904, 6098873631880, 206467, 223363, 7765320942728, 8315076756616, 8864832570504, 6416211397784, 6927815822488, 7494751505560, 7720084, 8613070392472, 9180006075544, 6098873631912, 6648629445800, 7198385259688, 7765320942760, 8315076756648, 8864832570536, 8095091656376, 256691, 273587, 8095091656392, 0, 0, 8095091656408, 0, 0],
  #[6416211416168, 6655928472680, 7205130638440, 241251, 8613070410856, 9180006093928, 4437887922296, 5242851787384, 5613222363768, 6098892456568, 6648648270456, 7198404084344, 241779, 8315095581304, 8864851395192, 6098873648264, 206467, 223363, 7765320959112, 8315076773000, 8864832586888, 6098873648280, 6648629462168, 7198385276056, 7765320959128, 8315076773016, 8864832586904, 6416211397800, 6927815822504, 7494751505576, 7720100, 8613070392488, 9180006075560, 8095108433592, 256691, 273587, 8095108433608, 0, 0, 8095108433624, 0, 0],
  #[6346340, 6870628, 241251, 8214116, 8754788, 4432462447224, 4982218261112, 5531974075000, 177, 6654627917944, 7204383731832, 241779, 8315112882808, 8864868696696, 177, 206467, 223363, 8095125734536, 8613121229960, 9180056913032, 177, 6654616143000, 7204371956888, 8095125734552, 8613121229976, 9180056913048, 177, 6654616143016, 7204371956904, 8095125734568, 8613121229992, 9180056913064, 177, 256691, 273587, 7765320976072, 8613121230536, 9180056913608, 7765320976088, 8613121230552, 9180056913624],
  #[6871140, 241251, 8324021540968, 8873223706728, 4432462971512, 4982218785400, 5531974599288, 6105408974968, 6712733991544, 7495043089016, 241779, 8315113407096, 8864869220984, 6105397200008, 206467, 223363, 8095142511752, 8315076814472, 8864832628360, 6105397200024, 6712733992088, 7204908827800, 8095142511768, 0, 0, 6105397200040, 6712733992104, 7204908827816, 8095142511784, 0, 0, 7765320992440, 256691, 273587, 7720132, 8613070392520, 9180006075592, 7765320992472, 8315076806360, 8864832620248],
  #[241251, 8324021541480, 8873223707240, 4432463495800, 4982219309688, 5531975123576, 6105945845880, 6928124707448, 7262489805432, 241779, 8315113931384, 8864869745272, 6105934070920, 206467, 223363, 8095159288968, 8315076831368, 8864832645256, 6105934070936, 6655689884824, 7262489805976, 8095159288984, 0, 0, 6105934070952, 6655689884840, 7262489805992, 8095159289000, 0, 0, 7765321008824, 256691, 273587, 7765321008840, 8315076822728, 8864832636616, 7720148, 8613070392536, 9180006075608],
  #[241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251, 241251],
  #[8461924, 4432481321592, 4982237135480, 5531992949368, 6098928632440, 6648684446328, 7198440260216, 241779, 8362001433208, 9180316009080, 6416245458056, 206467, 223363, 7773455123592, 8362001433736, 8872966751368, 6416245458072, 0, 0, 7773455123608, 8362001433752, 8872966751384, 6416245458088, 0, 0, 7773455123624, 8362001433768, 8872966751400, 7773455124152, 256691, 273587, 7773455124168, 8362001434312, 8872966751944, 7773455124184, 8362001434328, 8872966751960],
  #[4432481845880, 4982237659768, 5531993473656, 6098929156728, 6648684970616, 7198440784504, 241779, 8613397627512, 8911757247096, 6433962198152, 206467, 223363, 7773991994504, 8323747808392, 8911757247624, 6433962198168, 0, 0, 7773991994520, 8323747808408, 8911757247640, 6433962198184, 0, 0, 7773991994536, 8323747808424, 8911757247656, 7773991995064, 256691, 273587, 7773991995080, 8323747808968, 8911757248200, 7773991995096, 8323747808984, 8911757248216],
  #[4755572, 5279860, 6416211415160, 6606964, 7147636, 241779, 8613070409848, 9180006092920, 129, 206467, 223363, 129, 129, 129, 6098874139800, 6927900214424, 7494835897496, 7765321450648, 8315077264536, 8864833078424, 6098874139816, 6927900214440, 7494835897512, 7765321450664, 8315077264552, 8864833078440, 8112791619256, 256691, 273587, 8112791619272, 8315077273288, 8864833087176, 8112791619288, 8315077273816, 8864833087704],
  #[5280372, 6416211415672, 6655928472184, 7205130637944, 241779, 8613070410360, 9180006093432, 6098874156168, 206467, 223363, 7765321467016, 8315077280904, 8864833094792, 6416211398296, 6927815823000, 7494751506072, 7736980, 8613070392984, 9180006076056, 6098874156200, 6648629970088, 7198385783976, 7765321467048, 8315077280936, 8864833094824, 8112808396472, 256691, 273587, 8112808396488, 0, 0, 8112808396504, 0, 0],
  #[6416211416184, 6655928472696, 7205130638456, 241779, 8613070410872, 9180006093944, 6098874172552, 206467, 223363, 7765321483400, 8315077297288, 8864833111176, 6098874172568, 6648629986456, 7198385800344, 7765321483416, 8315077297304, 8864833111192, 6416211398312, 6927815823016, 7494751506088, 7736996, 8613070393000, 9180006076072, 8112825173688, 256691, 273587, 8112825173704, 0, 0, 8112825173720, 0, 0],
  #[6346356, 6870644, 241779, 8214132, 8754804, 177, 206467, 223363, 8112842474632, 8613138007176, 9180073690248, 177, 6654632920216, 7204388734104, 8112842474648, 8613138007192, 9180073690264, 177, 6654632920232, 7204388734120, 8112842474664, 8613138007208, 9180073690280, 177, 256691, 273587, 7765321500360, 8613138007752, 9180073690824, 7765321500376, 8613138007768, 9180073690840],
  #[6871156, 241779, 8324021540984, 8873223706744, 6105413977224, 206467, 223363, 8112859251848, 8315077338760, 8864833152648, 6105413977240, 6730450732184, 7204925605016, 8112859251864, 0, 0, 6105413977256, 6730450732200, 7204925605032, 8112859251880, 0, 0, 7765321516728, 256691, 273587, 7737028, 8613070393032, 9180006076104, 7765321516760, 8315077330648, 8864833144536],
  #[241779, 8324021541496, 8873223707256, 6105950848136, 206467, 223363, 8112876029064, 8315077355656, 8864833169544, 6105950848152, 6655706662040, 7280206546072, 8112876029080, 0, 0, 6105950848168, 6655706662056, 7280206546088, 8112876029096, 0, 0, 7765321533112, 256691, 273587, 7765321533128, 8315077347016, 8864833160904, 7737044, 8613070393048, 9180006076120],
  #[241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779, 241779],
  #[8461940, 6416262235272, 206467, 223363, 7773471900808, 8379718173832, 8872983528584, 6416262235288, 0, 0, 7773471900824, 8379718173848, 8872983528600, 6416262235304, 0, 0, 7773471900840, 8379718173864, 8872983528616, 7773471901368, 256691, 273587, 7773471901384, 8379718174408, 8872983529160, 7773471901400, 8379718174424, 8872983529176],
  #[6433978975368, 206467, 223363, 7774008771720, 8323764585608, 8929473987720, 6433978975384, 0, 0, 7774008771736, 8323764585624, 8929473987736, 6433978975400, 0, 0, 7774008771752, 8323764585640, 8929473987752, 7774008772280, 256691, 273587, 7774008772296, 8323764586184, 8929473988296, 7774008772312, 8323764586200, 8929473988312],
  #[206467, 223363, 129, 129, 129, 177, 6927968371864, 7494904054936, 7765357102232, 8315112916120, 8864868730008, 177, 6927968371880, 7494904054952, 7765357102248, 8315112916136, 8864868730024, 177, 256691, 273587, 7765338801864, 8613155309256, 9180090992328, 7765338801880, 8613155309272, 9180090992344],
  #[206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467, 206467],
  #[223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363, 223363],
  #[129, 129, 6098928141464, 6928019227800, 7494954910872, 225, 0, 0, 6098928141480, 6928019227816, 7494954910888, 225, 0, 0, 225, 256691, 273587, 225, 8322708145864, 8872463959752, 225, 8322708145880, 8872463959768],
  #[129, 6098928665752, 6928036005016, 7494971688088, 0, 8394179609752, 9180316042392, 6098928665768, 6928036005032, 7494971688104, 0, 8394179609768, 9180316042408, 7773489202872, 256691, 273587, 7773489202888, 8005316, 8873000830664, 7773489202904, 8005844, 8873000830680],
  #[6098929190040, 6928052782232, 7494988465304, 0, 8613397660824, 8943935423640, 6098929190056, 6928052782248, 7494988465320, 0, 8613397660840, 8943935423656, 7774026073784, 256691, 273587, 7774026073800, 8323781887688, 8529604, 7774026073816, 8323781887704, 8530132],
  #[6346388, 6870676, 8094956443288, 8214164, 8754836, 177, 6654674953384, 7204430767272, 7765357118632, 8315112932520, 8864868746408, 177, 256691, 273587, 7765339326152, 8613172086472, 9180107769544, 7765339326168, 8613172086488, 9180107769560],
  #[6871188, 8094956443800, 8324021541016, 8873223706776, 6105456010408, 6760899806376, 7495043138728, 7765357642920, 8315113456808, 8864869270696, 7765339342520, 256691, 273587, 8094956425928, 8613070410440, 9180006093512, 7765339342552, 8315095156440, 8864850970328],
  #[8094956444312, 8324021541528, 8873223707288, 6105992881320, 6928124757160, 7310655620264, 7765358167208, 8315113981096, 8864869794984, 7765339358904, 256691, 273587, 7765339358920, 8315095172808, 8864850986696, 8094956425944, 8613070410456, 9180006093528],
  #[7937172, 8461460, 6098928157864, 6648683971752, 7198439785640, 225, 8322732876968, 8872488690856, 225, 256691, 273587, 225, 8322724923080, 8872480736968, 225, 8322724923096, 8872480736984],
  #[8461972, 6098928682152, 6648684496040, 7198440309928, 7773513933992, 8410167248040, 9180316058792, 7773505980088, 256691, 273587, 7773505980104, 8410167248584, 8873017607880, 7773505980120, 8410167248600, 8873017607896],
  #[6098929206440, 6648685020328, 7198440834216, 7774050804904, 8613397677224, 8959923061928, 7774042851000, 256691, 273587, 7774042851016, 8323798664904, 8959923062472, 7774042851032, 8323798664920, 8959923062488],
  #[6346404, 6870692, 8094956443304, 8214180, 8754852, 177, 256691, 273587, 7765339850440, 8613188863688, 9180124546760, 7765339850456, 8613188863704, 9180124546776],
  #[6871204, 8094956443816, 8324021541032, 8873223706792, 7765339866808, 256691, 273587, 8094956426440, 8613070410952, 9180006094024, 7765339866840, 8315095680728, 8864851494616],
  #[8094956444328, 8324021541544, 8873223707304, 7765339883192, 256691, 273587, 7765339883208, 8315095697096, 8864851510984, 8094956426456, 8613070410968, 9180006094040],
  #[7937188, 8461476, 225, 256691, 273587, 225, 8322741700296, 8872497514184, 225, 8322741700312, 8872497514200],
  #[8461988, 7773522757304, 256691, 273587, 7773522757320, 8427883988680, 8873034385096, 7773522757336, 8427883988696, 8873034385112],
  #[7774059628216, 256691, 273587, 7774059628232, 8323815442120, 8977639802568, 7774059628248, 8323815442136, 8977639802584],
  #[256691, 273587, 225, 8613257021128, 9180192704200, 225, 8613257021144, 9180192704216],
  #[256691, 256691, 256691, 256691, 256691, 256691, 256691],
  #[273587, 273587, 273587, 273587, 273587, 273587],
  #[7937220, 8461508, 225, 8322784307416, 8872540121304],
  #[8462020, 7773565364440, 8462831453912, 9180316108504],
  #[7774102235352, 8613397726936, 9012587267800],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern5

namespace Pattern6

def rows : Array Nat := #[15199648742375424, 0, 0, 12582912, 6444548096, 6444548096, 196608, 805339136, 805339136, 1572864, 211106232795136, 211106232795136, 26800595927040, 0, 0, 384, 558345748544, 558345748544, 3072, 2533274790396416, 2533274790396416, 48, 4466765987848, 4466765987848, 3350074490880, 0, 0, 0, 384, 384, 0, 48, 48, 196608, 16777216, 16777216, 12582912, 4096, 4096, 196608, 16777216, 16777216, 12582912, 4096, 4096, 0, 3072, 3072, 1572864, 1, 1, 1572864, 1, 1]

def base : Array Nat := #[30, 225, 1793, 14337, 114689, 786434, 3145730, 12582914, 131076, 262148, 524292, 131080, 1048584, 2097160, 131088, 4194320, 8388624, 18688, 544, 1056, 4160, 8256, 32896, 65664]

def witnesses : Array (Array Nat) := #[
  #[156755, 173651, 81, 81, 81, 81, 81, 81, 4493761577576, 5259859591784, 5826795274856, 6098891391592, 206947, 223843, 7765338702440, 8315094516328, 8864850330216, 4493761577592, 5259859591800, 5826795274872, 6098891391608, 6648647205496, 7198403019384, 7765338702456, 257139, 274035, 189059, 6655944182408, 7205146348168, 238211, 8324036184712, 8873238350472, 6343751107736, 6648628905112, 7198384719000, 7993018549400, 8315076215960, 8864832029848, 6343751107752, 6648628905128, 7198384719016, 7993018549416, 8315076215976, 8864832029864, 238259, 8315076223672, 8864832037560, 7993018549960, 0, 0, 7993018549976, 0, 0],
  #[156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755, 156755],
  #[173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651, 173651],
  #[81, 81, 81, 81, 81, 4432462430824, 5259910447720, 5826846130792, 6143029019240, 206947, 223843, 7765357052520, 8315112866408, 8864868680296, 4432462430840, 5259910447736, 5826846130808, 6143029019256, 0, 0, 7765357052536, 257139, 274035, 189059, 6654599365768, 7204355179656, 238211, 8315076272776, 8864832086664, 5858452, 6654599365784, 7204355179672, 7994629162136, 8315112875160, 8864868689048, 5858980, 6654599365800, 7204355179688, 7994629162152, 8315112875688, 8864868689576, 238259, 8324036184760, 8873238350520, 7994629162696, 8315076265672, 8864832079560, 7994629162712, 8315076265688, 8864832079576],
  #[81, 81, 81, 81, 4432462955112, 5259927224936, 5826862908008, 6098873165928, 206947, 223843, 7765357576808, 8315113390696, 8864869204584, 4432462955128, 5259927224952, 5826862908024, 0, 6692784833144, 7511165977208, 7765357576824, 257139, 274035, 189059, 6683507745416, 7204892050568, 238211, 0, 0, 6105380422808, 6382740, 7204892050584, 7765357585560, 8315113399448, 8864869213336, 6105380422824, 6383268, 7204892050600, 7765357586088, 8315113399976, 8864869213864, 238259, 8315076282040, 8864832095928, 7992967711432, 8324036184776, 8873238350536, 7765320468184, 8315076282072, 8864832095960],
  #[81, 81, 81, 4432463479400, 5259944002152, 5826879685224, 6098873182824, 206947, 223843, 7765358101096, 8315113914984, 8864869728872, 4432463479416, 5259944002168, 5826879685240, 0, 6944247595640, 7242540647032, 7765358101112, 257139, 274035, 189059, 6655673107592, 7233263559304, 238211, 0, 0, 6105917293720, 6655673107608, 6907028, 7765358109848, 8315113923736, 8864869737624, 6105917293736, 6655673107624, 6907556, 7765358110376, 8315113924264, 8864869738152, 238259, 8315076298424, 8864832112312, 7765320484552, 8315076298440, 8864832112328, 7992967711448, 8324036184792, 8873238350552],
  #[81, 81, 4432480780904, 5259961303656, 5826896986728, 6098928091752, 206947, 223843, 7792296460904, 0, 0, 4432480780920, 5259961303672, 5826896986744, 6098928091768, 6648683905656, 7198439719544, 7792296460920, 257139, 274035, 189059, 6648629011080, 7198384824968, 238211, 8322657289352, 8872413103240, 6346972333208, 6648683914392, 7198439728280, 7431316, 8322657289368, 8872413103256, 6346972333224, 6648683914920, 7198439728808, 7431844, 8322657289384, 8872413103272, 238259, 8322657289912, 8872413103800, 7792296462024, 8322657289928, 8872413103816, 7792296462040, 8322657289944, 8872413103832],
  #[81, 4432481305192, 5259978080872, 5826913763944, 6098928616040, 206947, 223843, 0, 8342052274792, 9195365155432, 4432481305208, 5259978080888, 5826913763960, 6098928616056, 6648684429944, 7198440243832, 7765320526968, 257139, 274035, 189059, 0, 0, 238211, 8332775187080, 8872949974152, 6098928624792, 6648684438680, 7198440252568, 7773438346392, 7955604, 8872949974168, 6098928625320, 6648684439208, 7198440253096, 7773438346408, 7956132, 8872949974184, 238259, 8342052275896, 8872949974712, 7773438346952, 8342052275912, 8872949974728, 7773438346968, 8342052275928, 8872949974744],
  #[4432481829480, 5259994858088, 5826930541160, 6098929140328, 206947, 223843, 0, 8628446773864, 8891808088680, 4432481829496, 5259994858104, 5826930541176, 6098929140344, 6648684954232, 7198440768120, 7765320543864, 257139, 274035, 189059, 0, 0, 238211, 8323731031176, 8882531000968, 6098929149080, 6648684962968, 7198440776856, 7773975217304, 8323731031192, 8479892, 6098929149608, 6648684963496, 7198440777384, 7773975217320, 8323731031208, 8480420, 238259, 8323731031736, 8891808089784, 7773975217864, 8323731031752, 8891808089800, 7773975217880, 8323731031768, 8891808089816],
  #[97, 97, 97, 206947, 223843, 97, 97, 97, 4512066044536, 0, 0, 6098891407992, 6944023642744, 7510959325816, 7765338718840, 257139, 274035, 189059, 6622340, 7163012, 238211, 8324036185224, 8873238350984, 6343767884952, 6648629429400, 7198385243288, 7993035326616, 8315076740248, 8864832554136, 6343767884968, 6648629429416, 7198385243304, 7993035326632, 8315076740264, 8864832554152, 238259, 8315076747960, 8864832561848, 7993035327176, 8315094542536, 8864850356424, 7993035327192, 8315094543064, 8864850356952],
  #[97, 97, 206947, 223843, 97, 97, 97, 0, 5061821858424, 5826966815352, 6098891932280, 6944040419960, 7510976103032, 7765339243128, 257139, 274035, 189059, 6648629445768, 7198385259656, 238211, 8315076756616, 8864832570504, 6343700270232, 6622356, 7163028, 7992967711896, 8324036185240, 8873238351000, 6098873631912, 6648629445800, 7198385259688, 7765320942760, 8315076756648, 8864832570536, 238259, 0, 0, 7765339252936, 8315095066824, 8864850880712, 7765339253464, 8315095067352, 8864850881240],
  #[97, 206947, 223843, 97, 97, 97, 0, 5260048433784, 5611577672312, 6098892456568, 6944057197176, 7510992880248, 7765339767416, 257139, 274035, 189059, 6648629462152, 7198385276040, 238211, 8315076773000, 8864832586888, 6098873648280, 6648629462168, 7198385276056, 7765320959128, 8315076773016, 8864832586904, 6343700270248, 6622372, 7163044, 7992967711912, 8324036185256, 8873238351016, 238259, 0, 0, 7765339777224, 8315095591112, 8864851405000, 7765339777752, 8315095591640, 8864851405528],
  #[206947, 223843, 97, 97, 97, 4432462447224, 4982218261112, 5531974075000, 6161333486200, 6944074498680, 7511010181752, 7765357068920, 257139, 274035, 189059, 6654616142984, 7204371956872, 238211, 8315076797064, 8864832610952, 6161333486744, 6654616143000, 7204371956888, 7994645939352, 0, 0, 6161333486760, 6654616143016, 7204371956904, 7994645939368, 0, 0, 238259, 8324036185272, 8873238351032, 7994645939912, 8315076789960, 8864832603848, 7994645939928, 8315076789976, 8864832603864],
  #[206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947, 206947],
  #[223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843, 223843],
  #[97, 97, 4432480797304, 4982236611192, 5531992425080, 6098928108152, 6944125354616, 7511061037688, 7810600927864, 257139, 274035, 189059, 6944125355144, 7511061038216, 238211, 8322674066568, 8872429880456, 6346989110424, 6944125355160, 7511061038232, 7810600928408, 8322674066584, 8872429880472, 6346989110440, 6944125355176, 7511061038248, 7810600928424, 8322674066600, 8872429880488, 238259, 8322674067128, 8872429881016, 7448772, 8322674067144, 8872429881032, 7449300, 8322674067160, 8872429881048],
  #[97, 4432481321592, 4982237135480, 5531992949368, 6098928632440, 6944142131832, 7511077814904, 7765321051256, 257139, 274035, 189059, 6944142132360, 7511077815432, 238211, 8360356742280, 8872966751368, 0, 6944142132376, 7511077815448, 7773455123608, 8360356742296, 8872966751384, 0, 6944142132392, 7511077815464, 7773455123624, 8360356742312, 8872966751400, 238259, 8349954482872, 8872966751928, 7773455124168, 7973060, 8872966751944, 7773455124184, 7973588, 8872966751960],
  #[4432481845880, 4982237659768, 5531993473656, 6098929156728, 6944158909048, 7511094592120, 7765321068152, 257139, 274035, 189059, 6944158909576, 7511094592648, 238211, 8323747808392, 8910112556168, 0, 6944158909592, 7511094592664, 7773991994520, 8323747808408, 8910112556184, 0, 6944158909608, 7511094592680, 7773991994536, 8323747808424, 8910112556200, 238259, 8323747808952, 8899710296760, 7773991995080, 8323747808968, 8497348, 7773991995096, 8323747808984, 8497876],
  #[113, 113, 113, 113, 113, 113, 257139, 274035, 189059, 6655944183432, 7205146349192, 238211, 8228484, 8769156, 6343784662168, 6648629953688, 7198385767576, 7993052103832, 8315077264536, 8864833078424, 6343784662184, 6648629953704, 7198385767592, 7993052103848, 8315077264552, 8864833078440, 238259, 8628187694776, 9195123377848, 7993052104392, 8628187694792, 9195123377864, 7993052104408, 8628187694808, 9195123377880],
  #[113, 113, 113, 113, 113, 257139, 274035, 189059, 6648629970056, 7198385783944, 238211, 8315077280904, 8864833094792, 6343700270744, 6655944183448, 7205146349208, 7992967712408, 8228500, 8769172, 6098874156200, 6648629970088, 7198385783976, 7765321467048, 8315077280936, 8864833094824, 238259, 8628204471992, 9195140155064, 0, 8628204472008, 9195140155080, 0, 8628204472024, 9195140155096],
  #[113, 113, 113, 113, 257139, 274035, 189059, 6648629986440, 7198385800328, 238211, 8315077297288, 8864833111176, 6098874172568, 6648629986456, 7198385800344, 7765321483416, 8315077297304, 8864833111192, 6343700270760, 6655944183464, 7205146349224, 7992967712424, 8228516, 8769188, 238259, 8628221249208, 9195156932280, 0, 8628221249224, 9195156932296, 0, 8628221249240, 9195156932312],
  #[113, 113, 113, 257139, 274035, 189059, 6654632920200, 7204388734088, 238211, 8628238550152, 9195174233224, 6179637953688, 6654632920216, 7204388734104, 7994662716568, 8628238550168, 9195174233240, 6179637953704, 6654632920232, 7204388734120, 7994662716584, 8628238550184, 9195174233256, 238259, 8228532, 8769204, 7994662717128, 8315077314248, 8864833128136, 7994662717144, 8315077314264, 8864833128152],
  #[113, 113, 257139, 274035, 189059, 6729393767560, 7204925605000, 238211, 8628255327368, 9195191010440, 6105413977240, 6729393767576, 7204925605016, 0, 8628255327384, 9195191010456, 6105413977256, 6729393767592, 7204925605032, 0, 8628255327400, 9195191010472, 238259, 8315077330616, 8864833144504, 7992967712456, 8228548, 8769220, 7765321516760, 8315077330648, 8864833144536],
  #[113, 257139, 274035, 189059, 6655706662024, 7279149581448, 238211, 8628272104584, 9195207787656, 6105950848152, 6655706662040, 7279149581464, 0, 8628272104600, 9195207787672, 6105950848168, 6655706662056, 7279149581480, 0, 8628272104616, 9195207787688, 238259, 8315077347000, 8864833160888, 7765321533128, 8315077347016, 8864833160904, 7992967712472, 8228564, 8769236],
  #[257139, 274035, 189059, 6648630059656, 7198385873544, 238211, 8322690843784, 8872446657672, 6347005887640, 0, 0, 7828905395352, 8322690843800, 8872446657688, 6347005887656, 0, 0, 7828905395368, 8322690843816, 8872446657704, 238259, 8322690844344, 8872446658232, 7828905395912, 8322690844360, 8872446658248, 7828905395928, 8322690844376, 8872446658264],
  #[257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139, 257139],
  #[274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035, 274035],
  #[189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059, 189059],
  #[6871172, 238211, 8628069259400, 9195004942472, 6343869596824, 6743821649048, 7511166026904, 7993137038488, 8315113440408, 8864869254296, 6343869596840, 6743821649064, 7511166026920, 7993137038504, 8315113440424, 8864869254312, 238259, 8315094632120, 8864850446008, 7994595119304, 8628069241032, 9195004924104, 7765338818264, 8315094632152, 8864850446040],
  #[238211, 8628069259912, 9195004942984, 6343886374040, 6944247645336, 7293577462936, 7993153815704, 8315113964696, 8864869778584, 6343886374056, 6944247645352, 7293577462952, 7993153815720, 8315113964712, 8864869778600, 238259, 8315094648504, 8864850462392, 7765338834632, 8315094648520, 8864850462408, 7994595119320, 8628069241048, 9195004924120],
  #[238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211, 238211],
  #[8461956, 6343920452760, 6648684479640, 7198440293528, 7993187894424, 8393089090712, 9195365205144, 6343920452776, 6648684479656, 7198440293544, 7993187894440, 8393089090728, 9195365205160, 238259, 8393139947192, 8873000830648, 7773489202888, 8393139947208, 8873000830664, 7773489202904, 8393139947224, 8873000830680],
  #[6343937229976, 6648685003928, 7198440817816, 7993204671640, 8628446823576, 8942844904600, 6343937229992, 6648685003944, 7198440817832, 7993204671656, 8628446823592, 8942844904616, 238259, 8323781887672, 8942895761080, 7774026073800, 8323781887688, 8942895761096, 7774026073816, 8323781887704, 8942895761112],
  #[6346388, 6870676, 7992967747224, 8628069258904, 9195004941976, 6211680863400, 6654675478184, 7204431292072, 7765357118632, 8315112932520, 8864868746408, 238259, 8628069241528, 9195004924600, 7994696795848, 8315095140040, 8864850953928, 7994696795864, 8315095140056, 8864850953944],
  #[6871188, 7992967747736, 8628069259416, 9195004942488, 6105456535208, 6761436677288, 7511166043304, 7765357642920, 8315113456808, 8864869270696, 238259, 8315095156408, 8864850970296, 7994595119816, 8628069241544, 9195004924616, 7765339342552, 8315095156440, 8864850970328],
  #[7992967748248, 8628069259928, 9195004943000, 6105993406120, 6944247661736, 7311192491176, 7765358167208, 8315113981096, 8864869794984, 238259, 8315095172792, 8864850986680, 7765339358920, 8315095172808, 8864850986696, 7994595119832, 8628069241560, 9195004924632],
  #[7937172, 8461460, 6098928157864, 6648683971752, 7198439785640, 7860948305064, 8322733401768, 8872489215656, 238259, 8322724923064, 8872480736952, 7860948305608, 8322724923080, 8872480736968, 7860948305624, 8322724923096, 8872480736984],
  #[8461972, 6098928682152, 6648684496040, 7198440309928, 7773514458792, 8410704118952, 9195365221544, 238259, 8410704119480, 8873017607864, 7773505980104, 8410704119496, 8873017607880, 7773505980120, 8410704119512, 8873017607896],
  #[6098929206440, 6648685020328, 7198440834216, 7774051329704, 8628446839976, 8960459932840, 238259, 8323798664888, 8960459933368, 7774042851016, 8323798664904, 8960459933384, 7774042851032, 8323798664920, 8960459933400],
  #[6346404, 6870692, 7992967747240, 8628069258920, 9195004941992, 238259, 8628069242040, 9195004925112, 7994713573064, 8315095664328, 8864851478216, 7994713573080, 8315095664344, 8864851478232],
  #[6871204, 7992967747752, 8628069259432, 9195004942504, 238259, 8315095680696, 8864851494584, 7994595120328, 8628069242056, 9195004925128, 7765339866840, 8315095680728, 8864851494616],
  #[7992967748264, 8628069259944, 9195004943016, 238259, 8315095697080, 8864851510968, 7765339883208, 8315095697096, 8864851510984, 7994595120344, 8628069242072, 9195004925144],
  #[7937188, 8461476, 238259, 8322741700280, 8872497514168, 7878665045704, 8322741700296, 8872497514184, 7878665045720, 8322741700312, 8872497514200],
  #[8461988, 238259, 8428420859576, 8873034385080, 7773522757320, 8428420859592, 8873034385096, 7773522757336, 8428420859608, 8873034385112],
  #[238259, 8323815442104, 8978176673464, 7774059628232, 8323815442120, 8978176673480, 7774059628248, 8323815442136, 8978176673496],
  #[238259, 238259, 238259, 238259, 238259, 238259, 238259, 238259],
  #[8462004, 7994798507720, 8444577842888, 9195365254856, 7994798507736, 8444577842904, 9195365254872],
  #[7994815284936, 8628446873288, 8994333656776, 7994815284952, 8628446873304, 8994333656792],
  #[7937220, 8461508, 7913578432216, 8322784799448, 8872540613336],
  #[8462020, 7773565856472, 8463334246104, 9195365271256],
  #[7774102727384, 8628446889688, 9013090059992],
  #[7937236, 8461524],
  #[8462036],
  #[]
]

private theorem row0 : checkRow base rows witnesses 0 = true := by decide
private theorem row1 : checkRow base rows witnesses 1 = true := by decide
private theorem row2 : checkRow base rows witnesses 2 = true := by decide
private theorem row3 : checkRow base rows witnesses 3 = true := by decide
private theorem row4 : checkRow base rows witnesses 4 = true := by decide
private theorem row5 : checkRow base rows witnesses 5 = true := by decide
private theorem row6 : checkRow base rows witnesses 6 = true := by decide
private theorem row7 : checkRow base rows witnesses 7 = true := by decide
private theorem row8 : checkRow base rows witnesses 8 = true := by decide
private theorem row9 : checkRow base rows witnesses 9 = true := by decide
private theorem row10 : checkRow base rows witnesses 10 = true := by decide
private theorem row11 : checkRow base rows witnesses 11 = true := by decide
private theorem row12 : checkRow base rows witnesses 12 = true := by decide
private theorem row13 : checkRow base rows witnesses 13 = true := by decide
private theorem row14 : checkRow base rows witnesses 14 = true := by decide
private theorem row15 : checkRow base rows witnesses 15 = true := by decide
private theorem row16 : checkRow base rows witnesses 16 = true := by decide
private theorem row17 : checkRow base rows witnesses 17 = true := by decide
private theorem row18 : checkRow base rows witnesses 18 = true := by decide
private theorem row19 : checkRow base rows witnesses 19 = true := by decide
private theorem row20 : checkRow base rows witnesses 20 = true := by decide
private theorem row21 : checkRow base rows witnesses 21 = true := by decide
private theorem row22 : checkRow base rows witnesses 22 = true := by decide
private theorem row23 : checkRow base rows witnesses 23 = true := by decide
private theorem row24 : checkRow base rows witnesses 24 = true := by decide
private theorem row25 : checkRow base rows witnesses 25 = true := by decide
private theorem row26 : checkRow base rows witnesses 26 = true := by decide
private theorem row27 : checkRow base rows witnesses 27 = true := by decide
private theorem row28 : checkRow base rows witnesses 28 = true := by decide
private theorem row29 : checkRow base rows witnesses 29 = true := by decide
private theorem row30 : checkRow base rows witnesses 30 = true := by decide
private theorem row31 : checkRow base rows witnesses 31 = true := by decide
private theorem row32 : checkRow base rows witnesses 32 = true := by decide
private theorem row33 : checkRow base rows witnesses 33 = true := by decide
private theorem row34 : checkRow base rows witnesses 34 = true := by decide
private theorem row35 : checkRow base rows witnesses 35 = true := by decide
private theorem row36 : checkRow base rows witnesses 36 = true := by decide
private theorem row37 : checkRow base rows witnesses 37 = true := by decide
private theorem row38 : checkRow base rows witnesses 38 = true := by decide
private theorem row39 : checkRow base rows witnesses 39 = true := by decide
private theorem row40 : checkRow base rows witnesses 40 = true := by decide
private theorem row41 : checkRow base rows witnesses 41 = true := by decide
private theorem row42 : checkRow base rows witnesses 42 = true := by decide
private theorem row43 : checkRow base rows witnesses 43 = true := by decide
private theorem row44 : checkRow base rows witnesses 44 = true := by decide
private theorem row45 : checkRow base rows witnesses 45 = true := by decide
private theorem row46 : checkRow base rows witnesses 46 = true := by decide
private theorem row47 : checkRow base rows witnesses 47 = true := by decide
private theorem row48 : checkRow base rows witnesses 48 = true := by decide
private theorem row49 : checkRow base rows witnesses 49 = true := by decide
private theorem row50 : checkRow base rows witnesses 50 = true := by decide
private theorem row51 : checkRow base rows witnesses 51 = true := by decide
private theorem row52 : checkRow base rows witnesses 52 = true := by decide
private theorem row53 : checkRow base rows witnesses 53 = true := by decide

theorem verified : checkWitnesses base rows witnesses = true := by
  apply check_all_rows
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53

theorem triangleFree : triangleFreeRows rows = true := by decide

end Pattern6

/-- Labels place the root first, then the four parents, then three consecutive leaves per
branch, then the exterior vertices. In templates zero through five, the weighted center
arcs (source branch, target branch, weight) are respectively

* (0, -, 0), (0, 1, 2), (0, 2, 3), (1, 3, 3)
* (0, -, 0), (1, 0, 2), (1, 2, 3), (1, 3, 3)
* (0, 1, 1), (0, 2, 2), (0, 3, 3), (2, 1, 2)
* (0, 1, 1), (1, 2, 2), (1, 3, 3), (2, 0, 2)
* (0, 1, 1), (2, 0, 2), (2, 1, 2), (2, 3, 3)
* (0, 1, 2), (1, 2, 2), (2, 3, 2), (3, 0, 2)

Within each branch the center leaves are placed first in arc order, followed by the chosen
leaves in incoming arc order. In template six, all three stars are centered in branch zero.
The first leaves of branches one, two, and three are marked. The high vertex precedes the
six medium vertices. -/
def certifiedTemplate (i : Fin 7) : Order39Template :=
  ![⟨Pattern0.base, Pattern0.rows, Pattern0.witnesses⟩,
    ⟨Pattern1.base, Pattern1.rows, Pattern1.witnesses⟩,
    ⟨Pattern2.base, Pattern2.rows, Pattern2.witnesses⟩,
    ⟨Pattern3.base, Pattern3.rows, Pattern3.witnesses⟩,
    ⟨Pattern4.base, Pattern4.rows, Pattern4.witnesses⟩,
    ⟨Pattern5.base, Pattern5.rows, Pattern5.witnesses⟩,
    ⟨Pattern6.base, Pattern6.rows, Pattern6.witnesses⟩] i

private theorem certifiedTemplate_verified (i : Fin 7) :
    checkWitnesses (certifiedTemplate i).base (certifiedTemplate i).compatibility (certifiedTemplate i).witnesses = true := by
  fin_cases i
  · exact Pattern0.verified
  · exact Pattern1.verified
  · exact Pattern2.verified
  · exact Pattern3.verified
  · exact Pattern4.verified
  · exact Pattern5.verified
  · exact Pattern6.verified

private theorem certifiedTemplate_triangle_free (i : Fin 7) :
    triangleFreeRows (certifiedTemplate i).compatibility = true := by
  fin_cases i
  · exact Pattern0.triangleFree
  · exact Pattern1.triangleFree
  · exact Pattern2.triangleFree
  · exact Pattern3.triangleFree
  · exact Pattern4.triangleFree
  · exact Pattern5.triangleFree
  · exact Pattern6.triangleFree

private theorem certifiedTemplate_row_count (i : Fin 7) :
    (certifiedTemplate i).compatibility.size = proposedEdges.size := by
  rw [proposedEdges_count]
  fin_cases i <;> rfl

/-- A quartic graph with no triangles, squares, or eight-cycles cannot contain one of the
seven templates together with three distinct proposed inner edges. -/
theorem no_three_inner_edges_in_certified_template {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (regular : ∀ v, G.degree v = 4)
    (noSquare : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (noTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (noEight : ¬ cycleGraph 8 ⊑ G) (pattern : Fin 7)
    (labels : Fin (certifiedTemplate pattern).base.size ↪ V)
    (baseEdges : ∀ x y : Fin (certifiedTemplate pattern).base.size,
      (certifiedTemplate pattern).base[x.1]!.testBit y.1 = true → G.Adj (labels x) (labels y))
    {i j k : Fin proposedEdges.size} (ij : i < j) (jk : j < k)
    (chosenEdges : ∀ u ∈ ({i, j, k} : Finset (Fin proposedEdges.size)),
      ∀ x y : Fin (certifiedTemplate pattern).base.size,
        sameUndirectedEdge x.1 y.1 proposedEdges[u.1]! = true → G.Adj (labels x) (labels y)) : False := by
  let template := certifiedTemplate pattern
  have checked := certifiedTemplate_verified pattern
  have bit (a b : Fin proposedEdges.size) (ha : a ∈ ({i, j, k} : Finset (Fin proposedEdges.size)))
      (hb : b ∈ ({i, j, k} : Finset (Fin proposedEdges.size))) (ab : a < b) :
      template.compatibility[a.1]!.testBit b.1 = true := by
    apply checkedPairIsCompatible G regular noSquare noTriangle noEight checked ab labels
    intro x y mapped
    have cases : (template.base[x.1]!.testBit y.1 = true ∨ sameUndirectedEdge x.1 y.1 proposedEdges[a.1]! = true) ∨
        sameUndirectedEdge x.1 y.1 proposedEdges[b.1]! = true := by
      simpa only [augmentedEdge, Bool.or_eq_true] using mapped
    rcases cases with (inBase | inA) | inB
    · exact baseEdges x y inBase
    · exact chosenEdges a ha x y inA
    · exact chosenEdges b hb x y inB
  have iRow : i.1 < template.compatibility.size := (certifiedTemplate_row_count pattern).symm ▸ i.2
  have jRow : j.1 < template.compatibility.size := (certifiedTemplate_row_count pattern).symm ▸ j.2
  exact encoded_pair_relation_triangle_free template.compatibility (certifiedTemplate_triangle_free pattern) iRow jRow
    (bit i j (by simp) (by simp) ij) (bit i k (by simp) (by simp) (ij.trans jk))
    (bit j k (by simp) (by simp) jk)

end Erdos64Order39Certificates
