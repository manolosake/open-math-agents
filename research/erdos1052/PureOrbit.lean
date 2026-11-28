import research.erdos1052.FiniteOrbits

/-!
# Pure binary steps on the disjoint infinite orbits

Far enough up any of finitely many disjoint orbits, a shifted prime has
only its own predecessor as an odd factor, with multiplicity one.
-/

namespace Erdos1052.ForcedCore

theorem simple_shift_not_square {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
    (hp : p ∈ L) (hq : q ∈ L) : ¬p^2 ∣ 1+q := by
  classical
  intro hs
  have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
  obtain ⟨pr,ho,hc⟩ := H.primes p hp
  have up := H.capacity {q} sub p ho
  rw [Nat.factorization_eq_zero_of_not_dvd hc,if_pos hp] at up
  have nz : sigma c * shifts {q} ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have lo := (pr.pow_dvd_iff_le_factorization nz).mp
    (dvd_mul_of_dvd_right (by simpa [shifts] using hs) (sigma c))
  omega

theorem binary_step_of_sole_odd_factor {p q : ℕ} (hsmall : p < q) (hd : p ∣ 1+q)
    (hn : ¬p^2 ∣ 1+q) (unique : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ 1+q → s=p) :
    ∃ e : ℕ, 0<e ∧ q+1 = 2^e*p := by
  obtain ⟨t,ht⟩ := hd
  have tpos : 0<t := by
    by_contra! h
    have : t=0 := by omega
    simp [this] at ht
  have ht' : 1+(t-1) = t := by omega
  have pow : ∃ e : ℕ, t=2^e := by
    by_contra h
    have h' : ¬∃ e : ℕ, 1+(t-1) = 2^e := by rwa [ht']
    obtain ⟨s,pr,ho,hdiv⟩ := odd_factor_of_shift h'
    rw [ht'] at hdiv
    have eq := unique s pr ho (ht ▸ dvd_mul_of_dvd_right hdiv p)
    subst s
    apply hn
    rw [ht,pow_two]
    exact Nat.mul_dvd_mul_left p hdiv
  obtain ⟨e,he⟩ := pow
  have elo : 0<e := by
    by_contra! h
    have : e=0 := by omega
    simp [this] at he
    rw [he,mul_one] at ht
    omega
  exact ⟨e,elo,by rw [Nat.add_comm q,ht,he,Nat.mul_comm]⟩

theorem pure_orbit_steps {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
    (hm : (mersenneSupport L).Finite) (R : Finset ℕ) (mem : ∀ r ∈ R, r ∈ L)
    (inf : ∀ r ∈ R, (orbitValues (ascendingParent L) r).Infinite)
    (dis : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues (ascendingParent L) r)
      (orbitValues (ascendingParent L) s))
    (rem : (L \ orbitFamily (ascendingParent L) R).Finite) :
    ∃ K : ℕ, ∀ r ∈ R, ∀ n : ℕ, K ≤ n → ∃ e : ℕ, 0 < e ∧
      (ascendingParent L)^[n+1] r + 1 = 2^e*(ascendingParent L)^[n] r := by
  classical
  let f := ascendingParent L
  let X := L \ orbitFamily f R
  let Z := limitRoots c L ∪ ⋃ s ∈ X, limitParents L s
  have finiteZ : Z.Finite := (limit_roots_finite H hm).union
    (rem.biUnion fun s hs => limit_parents_finite H (H.primes s hs.1).1 (H.primes s hs.1).2.1)
  obtain ⟨B,hB⟩ := finiteZ.bddAbove
  refine ⟨B,?_⟩
  intro r hr n hn
  let p := f^[n] r
  let q := f^[n+1] r
  have inc := infinite_limit_orbit_strict H (mem r hr) (inf r hr)
  have lo : p < q := inc (Nat.lt_succ_self n)
  have big : B < q := (show B ≤ n by omega).trans_lt ((Nat.lt_succ_self n).trans_le (inc.id_le (n+1)))
  have outside : q ∉ Z := fun hz => big.not_ge (hB hz)
  have pm : p ∈ L := limit_orbit_mem (mem r hr) n
  have qm : q ∈ L := limit_orbit_mem (mem r hr) (n+1)
  have pq : f p=q := (Function.iterate_succ_apply' f n r).symm
  have pd : p ∣ 1+q := by
    rcases ascendingParent_alternative L p with h | h
    · exact False.elim (lo.ne (h.symm.trans pq))
    · exact pq ▸ h.2
  apply binary_step_of_sole_odd_factor lo pd (simple_shift_not_square H pm qm)
  intro s sp so sd
  have sc : ¬s ∣ c := by
    intro hsc
    apply outside
    left
    right
    apply Set.mem_iUnion.mpr
    refine ⟨s,Set.mem_iUnion.mpr ⟨?_,qm,sd⟩⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,hsc,hc.ne'⟩,so⟩
  have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using qm
  have sm := H.forced {q} sub s sp so sc (dvd_mul_of_dvd_right (by simpa [shifts] using sd) (sigma c))
  have sf : s ∈ orbitFamily f R := by
    by_contra hx
    apply outside
    right
    exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨⟨sm,hx⟩,qm,sd⟩⟩
  obtain ⟨t,ht,m,hmt⟩ := sf
  change f^[m] t = s at hmt
  have sq : f^[m+1] t=q := by
    rw [Function.iterate_succ_apply',hmt]
    exact ascendingParent_eq H sm ⟨qm,sd⟩
  have tr : t=r := by
    by_contra ne
    exact Set.disjoint_left.mp (dis t ht r hr ne) (show q ∈ orbitValues f t from ⟨m+1,sq⟩)
      (show q ∈ orbitValues f r from ⟨n+1,rfl⟩)
  subst t
  have ix : m+1=n+1 := inc.injective sq
  have : m=n := by omega
  rw [this] at hmt
  exact hmt.symm

end Erdos1052.ForcedCore
