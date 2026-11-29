import research.erdos1052.RayTernaryJoint

/-!
# Which multiplier choices can share a bounded rational remainder?

For integer states between 1 and D, a fixed state cannot have both the
minimum and the maximum tail multiplier as two different successors.
In particular, every two-valued tail with such states is eventually periodic.
The separated-alphabet observation also generalizes the dyadic uniqueness
argument of futurum-dev in open-math-agents PR 52532.
-/

namespace Erdos1052.ForcedCore

private theorem period_of_determined_states {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (determined : ∀ i ≥ N, ∀ j ≥ N, t i = t j → m i = m j) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  obtain ⟨i,j,lt,eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun z : ℕ => t (N+z)) (t := Set.Icc (0:ℤ) D)
    (fun z => ⟨(bounds _).1.le,(bounds _).2⟩) (Set.finite_Icc ..)
  let K := N+i
  let d := j-i
  have base : t K = t (K+d) := by
    have id : K+d = N+j := by dsimp [K,d]; omega
    rw [id]
    exact eq
  have paired (k : ℕ) : t (K+k) = t (K+k+d) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have sameM := determined (K+k) (by dsimp [K]; omega) (K+k+d) (by dsimp [K]; omega) ih
      have e := carry (K+k)
      rw [sameM,ih,carry (K+k+d)] at e
      have en : t (K+k+1) = t (K+k+d+1) := by omega
      have left : K + (k+1) = K+k+1 := by omega
      have right : K+(k+1)+d = K+k+d+1 := by omega
      change t (K+(k+1)) = t (K+(k+1)+d)
      rw [right,left]
      exact en
  refine ⟨K,d,by dsimp [K]; omega,by dsimp [d]; omega,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (determined (K+k) (by dsimp [K]; omega) (K+k+d) (by dsimp [K]; omega) (paired k)).symm

theorem ray_period_of_separated_states {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (sep : ∀ i ≥ N, ∀ j ≥ N, m i < m j → 2*m i ≤ m j) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  apply period_of_determined_states bounds carry
  intro i hi j hj same
  have cannot (a b : ℕ) (ha : N ≤ a) (hb : N ≤ b) (hab : t a = t b) : ¬m a < m b := by
    intro lt
    have ratio : 2*(m a:ℤ) ≤ (m b:ℤ) := by exact_mod_cast sep a ha b hb lt
    have bound := mul_le_mul_of_nonneg_right ratio (bounds a).1.le
    have ea := carry a
    have eb := carry b
    rw [←hab] at eb
    nlinarith only [bound,ea,eb,(bounds (a+1)).1,(bounds (b+1)).2]
  exact Nat.le_antisymm (Nat.le_of_not_gt (cannot j i hj hi same.symm))
    (Nat.le_of_not_gt (cannot i j hi hj same))

theorem ray_extreme_multipliers_separate {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N a b : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (letters : ∀ i ≥ N, a ≤ m i ∧ m i ≤ b) (lt : a < b) :
    ∀ i ≥ N, ∀ j ≥ N, m i = a → m j = b → t i ≠ t j := by
  classical
  let T := (Finset.Icc (1:ℤ) D).filter fun z => ∃ i ≥ N, t i = z
  have mem (i : ℕ) (hi : N ≤ i) : t i ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(bounds i).1,(bounds i).2⟩,i,hi,rfl⟩
  have ne : T.Nonempty := ⟨t N,mem N le_rfl⟩
  let l := T.min' ne
  let u := T.max' ne
  have small (i : ℕ) (hi : N ≤ i) : l ≤ t i := Finset.min'_le _ _ (mem i hi)
  have big (i : ℕ) (hi : N ≤ i) : t i ≤ u := Finset.le_max' _ _ (mem i hi)
  obtain ⟨il,hil,hl⟩ := (Finset.mem_filter.mp (show l ∈ T from T.min'_mem ne)).2
  obtain ⟨iu,hiu,hu⟩ := (Finset.mem_filter.mp (show u ∈ T from T.max'_mem ne)).2
  have lpos : 0 < l := hl ▸ (bounds il).1
  have uD : u ≤ D := hu ▸ (bounds iu).2
  have lo : D+l ≤ (b:ℤ)*l := by
    have e := carry il
    have bnd : (m il:ℤ) ≤ (b:ℤ) := by exact_mod_cast (letters il hil).2
    have pay := mul_le_mul_of_nonneg_right bnd (bounds il).1.le
    rw [hl] at e pay
    linarith only [e,pay,small (il+1) (by omega)]
  have hi : (a:ℤ)*u ≤ D+u := by
    have e := carry iu
    have bnd : (a:ℤ) ≤ (m iu:ℤ) := by exact_mod_cast (letters iu hiu).1
    have pay := mul_le_mul_of_nonneg_right bnd (bounds iu).1.le
    rw [hu] at e pay
    linarith only [e,pay,big (iu+1) (by omega)]
  have ab : (a:ℤ)+1 ≤ (b:ℤ) := by exact_mod_cast lt
  have diff := mul_le_mul_of_nonneg_right ab ((bounds N).1.le.trans (bounds N).2)
  have gap : (a:ℤ)*(D+u) < (b:ℤ)*(D+l) := by
    nlinarith only [lo,hi,diff,lpos,uD]
  intro i hni j hnj ei ej same
  have e1 := carry i
  have e2 := carry j
  rw [ei,same] at e1
  rw [ej] at e2
  have below := mul_le_mul_of_nonneg_left (small (i+1) (by omega)) (Nat.cast_nonneg b (α:=ℤ))
  have above := mul_le_mul_of_nonneg_left (big (j+1) (by omega)) (Nat.cast_nonneg a (α:=ℤ))
  have cross : (b:ℤ)*(D+t (i+1)) = (a:ℤ)*(D+t (j+1)) := by rw [←e1,←e2]; ring
  nlinarith only [gap,below,above,cross]

theorem ray_period_of_two_multipliers {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N a b : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (letters : ∀ i ≥ N, m i = a ∨ m i = b) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  apply period_of_determined_states bounds carry
  intro i hi j hj same
  by_contra diff
  wlog lt : m i < m j generalizing i j
  · exact this j hj i hi same.symm (Ne.symm diff) (by omega)
  have endpoints (k : ℕ) (hk : N ≤ k) : m i ≤ m k ∧ m k ≤ m j := by
    rcases letters i hi with e | e <;> rcases letters j hj with e' | e' <;>
      rcases letters k hk with g | g <;> omega
  exact ray_extreme_multipliers_separate bounds carry endpoints lt i hi j hj rfl rfl same

end Erdos1052.ForcedCore
