import OMAReductions.R_Erdos567_erdos_567_parts_ii_R1_H2_R1
import Mathlib

/-! A uniform finite Ramsey estimate for the small orders in Erdős 567(ii). -/

open scoped Classical
open Finset

-- A finite two-colour bound, proved directly on subsets of the host.
-- Removing one vertex leaves enough neighbours or enough non-neighbours
-- to decrease the corresponding target size by one.
private theorem twoColour {N : ℕ} (C : SimpleGraph (Fin N)) (r b : ℕ) (s : Finset (Fin N))
    (hs : 2 ^ (r + b) ≤ s.card) :
    (∃ t ⊆ s, t.card = r ∧ (t : Set _).Pairwise C.Adj) ∨
    (∃ t ⊆ s, t.card = b ∧ (t : Set _).Pairwise (fun i j => ¬ C.Adj i j)) := by
  induction r generalizing b s with
  | zero => exact Or.inl ⟨∅, empty_subset _, rfl, by simp⟩
  | succ r ir =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, empty_subset _, rfl, by simp⟩
    | succ b ib =>
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let a := (s.erase x).filter (C.Adj x)
      let d := (s.erase x).filter (fun y => ¬ C.Adj x y)
      have ha : a ⊆ s.erase x := filter_subset _ _
      have hd : d ⊆ s.erase x := filter_subset _ _
      have split : a.card + d.card = s.card - 1 :=
        ((s.erase x).card_filter_add_card_filter_not (C.Adj x)).trans (card_erase_of_mem hx)
      rw [show r + 1 + (b + 1) = (r + (b + 1)) + 1 by omega, pow_succ] at hs
      by_cases h : 2 ^ (r + (b + 1)) ≤ a.card
      · rcases ir (b + 1) a h with ⟨t, ht, hcard, hp⟩ | ⟨t, ht, hcard, hp⟩
        · have hn : x ∉ t := fun hxt => notMem_erase x s (ha (ht hxt))
          refine Or.inl ⟨insert x t, insert_subset hx (ht.trans (ha.trans (erase_subset _ _))),
            (card_insert_of_notMem hn).trans (by rw [hcard]), ?_⟩
          rw [coe_insert, Set.pairwise_insert]
          refine ⟨hp, fun y hy _ => ?_⟩
          have hxy : C.Adj x y := (mem_filter.mp (ht hy)).2
          exact ⟨hxy, hxy.symm⟩
        · exact Or.inr ⟨t, ht.trans (ha.trans (erase_subset _ _)), hcard, hp⟩
      · have h' : 2 ^ (r + 1 + b) ≤ d.card := by
          rw [show r + 1 + b = r + (b + 1) by omega]
          omega
        rcases ib d h' with ⟨t, ht, hcard, hp⟩ | ⟨t, ht, hcard, hp⟩
        · exact Or.inl ⟨t, ht.trans (hd.trans (erase_subset _ _)), hcard, hp⟩
        · have hn : x ∉ t := fun hxt => notMem_erase x s (hd (ht hxt))
          refine Or.inr ⟨insert x t, insert_subset hx (ht.trans (hd.trans (erase_subset _ _))),
            (card_insert_of_notMem hn).trans (by rw [hcard]), ?_⟩
          rw [coe_insert, Set.pairwise_insert]
          refine ⟨hp, fun y hy _ => ?_⟩
          have hxy : ¬ C.Adj x y := (mem_filter.mp (ht hy)).2
          exact ⟨hxy, fun h' => hxy h'.symm⟩

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_ii_R1_H2_R1.H1 := by
  refine ⟨4096, by decide, ?_⟩
  intro n hn H hH C
  by_cases hz : n = 0
  · subst n
    exact Or.inr ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have hE : 0 < E.card := by
    let v : Fin n := ⟨0, Nat.pos_of_ne_zero hz⟩
    obtain ⟨w, hw⟩ := hH v
    have hlt : v < w := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le _)) hw.ne
    exact card_pos.mpr ⟨(v,w), mem_filter.mpr ⟨mem_univ _, hlt, hw⟩⟩
  have hsize : 2 ^ (6 + 6) ≤ (univ : Finset (Fin (4096 * E.card))).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  rcases twoColour C 6 6 univ hsize with ⟨t, _, ht, hp⟩ | ⟨t, _, ht, hp⟩
  · let a : Fin 3 → Fin 6 := fun i => ⟨i.val, by omega⟩
    let b : Fin 3 → Fin 6 := fun i => ⟨i.val + 3, by omega⟩
    have ha : Function.Injective a := by intro i j h; apply Fin.ext; exact congrArg (@Fin.val 6) h
    have hb : Function.Injective b := by
      intro i j h
      exact Fin.ext (Nat.add_right_cancel (show i.val + 3 = j.val + 3 from congrArg (@Fin.val 6) h))
    have hd : ∀ i j, a i ≠ b j := by
      intro i j he
      have : i.val = j.val + 3 := congrArg (@Fin.val 6) he
      omega
    let f := t.orderEmbOfFin ht
    refine Or.inl ⟨f ∘ a, f ∘ b, f.injective.comp ha, f.injective.comp hb,
      fun i j => f.injective.ne (hd i j), ?_⟩
    exact fun i j => hp (orderEmbOfFin_mem t ht (a i)) (orderEmbOfFin_mem t ht (b j))
      (f.injective.ne (hd i j))
  · let f := t.orderEmbOfFin ht
    have hi : Function.Injective (Fin.castLE hn) := by
      intro i j hij
      exact Fin.ext (congrArg (@Fin.val 6) hij)
    refine Or.inr ⟨f ∘ Fin.castLE hn, f.injective.comp hi, ?_⟩
    exact fun u v huv => hp (orderEmbOfFin_mem t ht (Fin.castLE hn u))
      (orderEmbOfFin_mem t ht (Fin.castLE hn v)) ((f.injective.comp hi).ne huv.ne)
