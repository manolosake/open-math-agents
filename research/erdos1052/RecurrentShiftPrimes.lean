import research.erdos1052.MultipleChains

/-!
# Small prime divisors of shifts of escaping marked primes

In the core-coprime case of @DPS0340, any fixed odd prime dividing the
shift of an escaping marked prime infinitely often uses the unique copy
available outside the core. It belongs to the limit but divides neither
the unitary divisor sum of the core nor any shift in the limiting support.
The finite-Mersenne forest decomposition confines all such primes to a
single finite set. This argument uses the balanced completion identities
of @Progren and the forced-prime closure proposed by @edzhuang.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

/-- Support primes whose single available copy is unused by all fixed
factors of the unitary divisor sum. -/
def unusedShiftPrimes (c : ℕ) (L : Set ℕ) : Set ℕ :=
  {t ∈ L | ¬t ∣ sigma c ∧ ∀ q ∈ L, ¬t ∣ 1+q}

private theorem excludes_second_shift_factor {a c k t : ℕ} {S D : Finset ℕ}
    (H : Completion a c S) (sub : D ⊆ S) (mem : k ∈ S) (out : k ∉ D)
    (pr : t.Prime) (odd : t ≠ 2) (outside : ¬t ∣ c) (div : t ∣ 1+k) :
    ¬t ∣ sigma c*shifts D := by
  intro hd
  have bad := odd_budget H (Finset.insert_subset mem sub) pr odd
  rw [if_neg outside] at bad
  apply bad
  have eq : sigma c*shifts (insert k D) = (sigma c*shifts D)*(1+k) := by
    simp only [shifts,Finset.prod_insert out]
    ring
  rw [eq]
  exact (pow_two t).symm ▸ Nat.mul_dvd_mul hd div

theorem recurrent_pure_shift_divisor {c t : ℕ} {a k : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (mem : ∀ n, k n ∈ S n) (pure : ∀ n, Nat.Coprime (1+k n) c)
    (grows : Tendsto k atTop atTop) (pr : t.Prime) (odd : t ≠ 2)
    (often : ∃ᶠ n in atTop, t ∣ 1+k n) : t ∈ unusedShiftPrimes c L := by
  obtain ⟨j,hj⟩ := often.exists
  have outside := pr.coprime_iff_not_dvd.mp ((pure j).coprime_dvd_left hj)
  obtain ⟨i,hi,ht⟩ := (often.and_eventually (hs t)).exists
  have tmem : t ∈ L := by
    apply ht.mp
    apply forced_prime (H i) (D := {k i}) (by simpa using mem i) pr odd outside
    exact dvd_mul_of_dvd_right (by simpa [shifts] using hi) _
  have free (D : Finset ℕ) (sub : (D : Set ℕ) ⊆ L) : ¬t ∣ sigma c*shifts D := by
    have large := grows.eventually (eventually_gt_atTop (D.sup id))
    obtain ⟨n,hn,hd,lo⟩ := (often.and_eventually ((stable_finite_subset hs sub).and large)).exists
    have out : k n ∉ D := fun h => lo.not_ge (Finset.le_sup (f := id) h)
    exact excludes_second_shift_factor (H n) hd (mem n) out pr odd outside hn
  refine ⟨tmem,?_,?_⟩
  · simpa [shifts] using free ∅ (by simp)
  · intro q hq hd
    apply free {q} (by simpa using hq)
    exact dvd_mul_of_dvd_right (by simpa [shifts] using hd) _

theorem recurrent_pure_pair_divisor {c t : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (mem : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (pure : ∀ n, Nat.Coprime (1+p n) c ∧ Nat.Coprime (1+r n) c)
    (grows : Tendsto (fun n => min (p n) (r n)) atTop atTop)
    (pr : t.Prime) (odd : t ≠ 2) (often : ∃ᶠ n in atTop, t ∣ 1+p n ∨ t ∣ 1+r n) :
    t ∈ unusedShiftPrimes c L := by
  rcases frequently_or_distrib.mp often with h | h
  · exact recurrent_pure_shift_divisor H hs (fun n => (mem n).1) (fun n => (pure n).1)
      (tendsto_atTop_mono (fun n => min_le_left (p n) (r n)) grows) pr odd h
  · exact recurrent_pure_shift_divisor H hs (fun n => (mem n).2) (fun n => (pure n).2)
      (tendsto_atTop_mono (fun n => min_le_right (p n) (r n)) grows) pr odd h

theorem unusedShiftPrimes_finite_of_binary_tails {c : ℕ} {L : Set ℕ}
    (tails : HasMultipleBinaryTails L) : (unusedShiftPrimes c L).Finite := by
  obtain ⟨R,D,Q,e,_,cover,_,_,steps⟩ := tails
  apply D.finite_toSet.subset
  intro t ht
  have tmem := ht.1
  rw [cover] at tmem
  rcases tmem with hd | ⟨r,hr,n,rfl⟩
  · exact hd
  · have next : Q r (n+1) ∈ L := by
      rw [cover]
      exact Or.inr ⟨r,hr,n+1,rfl⟩
    apply False.elim
    apply ht.2.2 _ next
    rw [Nat.add_comm 1, (steps r hr n).2]
    exact dvd_mul_left _ _

theorem finite_mersennes_finite_unused {c : ℕ} {L : Set ℕ} (hc : 0<c)
    (H : LimitingSupport c L) (hm : (mersenneSupport L).Finite) :
    (unusedShiftPrimes c L).Finite :=
  unusedShiftPrimes_finite_of_binary_tails (finite_mersennes_force_multiple_chains hc H hm)

theorem small_pure_shift_divisors_eventually {c : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (mem : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (pure : ∀ n, Nat.Coprime (1+p n) c ∧ Nat.Coprime (1+r n) c)
    (grows : Tendsto (fun n => min (p n) (r n)) atTop atTop) (B : ℕ) :
    ∀ᶠ n in atTop, ∀ t ≤ B, t.Prime → t ≠ 2 → (t ∣ 1+p n ∨ t ∣ 1+r n) →
      t ∈ unusedShiftPrimes c L := by
  classical
  have one (t : ℕ) : ∀ᶠ n : ℕ in atTop, t.Prime → t ≠ 2 → (t ∣ 1+p n ∨ t ∣ 1+r n) →
      t ∈ unusedShiftPrimes c L := by
    by_cases h : ∃ᶠ n in atTop, t ∣ 1+p n ∨ t ∣ 1+r n
    · exact Eventually.of_forall fun _ pr odd _ => recurrent_pure_pair_divisor H hs mem pure grows pr odd h
    · filter_upwards [not_frequently.mp h] with n hn
      exact fun _ _ hd => False.elim (hn hd)
  filter_upwards [(eventually_all_finset (Finset.range (B+1))).mpr fun t _ => one t] with n hn
  exact fun t ht => hn t (Finset.mem_range.mpr (by omega))

end Erdos1052.ForcedCore
