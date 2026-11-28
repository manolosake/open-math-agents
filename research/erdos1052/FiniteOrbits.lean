import research.erdos1052.LimitForest

/-!
# Disjoint infinite orbits from finitely many starting points

Two orbits of one map agree from a meeting point onward, so finitely many
orbits reduce to disjoint infinite representatives and a finite remainder.
-/

namespace Erdos1052.ForcedCore

def orbitValues (f : ℕ → ℕ) (r : ℕ) : Set ℕ := Set.range fun n : ℕ => f^[n] r

def orbitFamily (f : ℕ → ℕ) (B : Finset ℕ) : Set ℕ := {x | ∃ r ∈ B, x ∈ orbitValues f r}

theorem orbitFamily_insert (f : ℕ → ℕ) (r : ℕ) (B : Finset ℕ) :
    orbitFamily f (insert r B) = orbitValues f r ∪ orbitFamily f B := by
  ext x
  simp [orbitFamily,or_and_right,exists_or]

theorem orbit_difference_finite {f : ℕ → ℕ} {r s : ℕ}
    (meet : ¬Disjoint (orbitValues f r) (orbitValues f s)) :
    (orbitValues f r \ orbitValues f s).Finite := by
  classical
  obtain ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ := Set.not_disjoint_iff.mp meet
  change f^[i] r = x at hi
  change f^[j] s = x at hj
  have same (t : ℕ) : f^[t+i] r = f^[t+j] s := by rw [Function.iterate_add_apply,
    Function.iterate_add_apply,hi,hj]
  let P := (Finset.range i).image fun n => f^[n] r
  apply P.finite_toSet.subset
  rintro y ⟨⟨k,rfl⟩,hn⟩
  by_cases hk : k < i
  · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  · apply False.elim
    apply hn
    refine ⟨(k-i)+j,?_⟩
    simpa only [Nat.sub_add_cancel (by omega : i ≤ k)] using (same (k-i)).symm

theorem finite_family_orbit_representatives (f : ℕ → ℕ) (B : Finset ℕ) :
    ∃ R : Finset ℕ, R ⊆ B ∧ (∀ r ∈ R, (orbitValues f r).Infinite) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues f r) (orbitValues f s)) ∧
      (orbitFamily f B \ orbitFamily f R).Finite := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp,by simp⟩
  | @insert r B hr ih =>
    obtain ⟨R,sub,inf,dis,remaining⟩ := ih
    have sub' : R ⊆ insert r B := sub.trans (Finset.subset_insert _ _)
    have keep (h : (orbitValues f r \ orbitFamily f R).Finite) :
        (orbitFamily f (insert r B) \ orbitFamily f R).Finite := by
      rw [orbitFamily_insert,Set.union_sdiff_distrib]
      exact h.union remaining
    by_cases hfin : (orbitValues f r).Finite
    · exact ⟨R,sub',inf,dis,keep (hfin.subset Set.sdiff_subset)⟩
    by_cases hits : ∃ s ∈ R, ¬Disjoint (orbitValues f r) (orbitValues f s)
    · obtain ⟨s,hs,hm⟩ := hits
      apply Exists.intro R
      refine ⟨sub',inf,dis,keep ((orbit_difference_finite hm).subset ?_)⟩
      exact fun x hx => ⟨hx.1,fun hh => hx.2 ⟨s,hs,hh⟩⟩
    · have apart (s : ℕ) (hs : s ∈ R) : Disjoint (orbitValues f r) (orbitValues f s) := by
        by_contra hn
        exact hits ⟨s,hs,hn⟩
      refine ⟨insert r R,Finset.insert_subset (Finset.mem_insert_self ..) sub',?_,?_,?_⟩
      · intro s hs
        rcases Finset.mem_insert.mp hs with h | h
        · exact h ▸ hfin
        · exact inf s h
      · intro s hs t ht hne
        by_cases hsr : s=r
        · subst s
          exact apart t ((Finset.mem_insert.mp ht).resolve_left (Ne.symm hne))
        · have hsR := (Finset.mem_insert.mp hs).resolve_left hsr
          by_cases htr : t=r
          · subst t
            exact (apart s hsR).symm
          · exact dis s hsR t ((Finset.mem_insert.mp ht).resolve_left htr) hne
      · rw [orbitFamily_insert,orbitFamily_insert]
        apply remaining.subset
        intro x hx
        refine ⟨hx.1.resolve_left (fun h => hx.2 (Or.inl h)),fun h => hx.2 (Or.inr h)⟩

theorem finite_orbit_of_fixed_iterate {f : ℕ → ℕ} {r n : ℕ}
    (hfix : f (f^[n] r) = f^[n] r) : (orbitValues f r).Finite := by
  classical
  let P := (Finset.range (n+1)).image fun k => f^[k] r
  apply P.finite_toSet.subset
  rintro x ⟨k,rfl⟩
  by_cases hk : k ≤ n
  · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
  · have eq : f^[k] r = f^[n] r := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : n≤k), Function.iterate_add_apply]
      exact Function.iterate_fixed hfix _
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),eq.symm⟩

theorem limit_root_mem {c r : ℕ} {L : Set ℕ} (h : r ∈ limitRoots c L) : r ∈ L := by
  rcases h with h | h
  · exact h.1
  · obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hp
    exact hm.1

theorem ascendingParent_alternative (L : Set ℕ) (p : ℕ) :
    ascendingParent L p = p ∨ ascendingParent L p ∈ limitParents L p := by
  classical
  by_cases h : ∃ t, t ∈ limitParents L p
  · right
    simpa only [ascendingParent,dif_pos h] using h.choose_spec
  · left
    simp [ascendingParent,h]

theorem limit_orbit_mem {L : Set ℕ} {r : ℕ} (hr : r ∈ L) (n : ℕ) :
    (ascendingParent L)^[n] r ∈ L := by
  induction n with
  | zero => exact hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ascendingParent_alternative L ((ascendingParent L)^[n] r) with h | h
    · rwa [h]
    · exact h.1

theorem infinite_limit_orbit_strict {c r : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hr : r ∈ L) (inf : (orbitValues (ascendingParent L) r).Infinite) :
    StrictMono fun n : ℕ => (ascendingParent L)^[n] r := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [Function.iterate_succ_apply']
  rcases ascendingParent_alternative L ((ascendingParent L)^[n] r) with h | h
  · exact False.elim (inf (finite_orbit_of_fixed_iterate h))
  · obtain ⟨pm,hd⟩ := h
    obtain ⟨pp,po,_⟩ := H.primes _ pm
    obtain ⟨qp,qo,_⟩ := H.primes _ (limit_orbit_mem hr n)
    have hc := child_size pp po qp qo hd
    have h2 := qp.two_le
    omega

theorem limit_disjoint_orbits {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hm : (mersenneSupport L).Finite) :
    ∃ R : Finset ℕ, (∀ r ∈ R, r ∈ L) ∧ (∀ r ∈ R, (orbitValues (ascendingParent L) r).Infinite) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues (ascendingParent L) r)
        (orbitValues (ascendingParent L) s)) ∧ (L \ orbitFamily (ascendingParent L) R).Finite := by
  classical
  let hB := limit_roots_finite H hm
  obtain ⟨R,sub,inf,dis,rem⟩ := finite_family_orbit_representatives (ascendingParent L) hB.toFinset
  refine ⟨R,fun r hr => limit_root_mem (hB.mem_toFinset.mp (sub hr)),inf,dis,rem.subset ?_⟩
  intro q hq
  obtain ⟨r,hr,n,hn⟩ := limit_reached_from_root hc H q hq.1
  exact ⟨⟨r,hB.mem_toFinset.mpr hr,n,hn⟩,hq.2⟩

end Erdos1052.ForcedCore
