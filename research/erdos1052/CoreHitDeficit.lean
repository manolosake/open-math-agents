import research.erdos1052.MultipleChains

/-!
# A core divisor loses one unit of capacity along escaping shifted seeds

At a fixed odd core, if one shift of two escaping primes meets the core
on every completion, one fixed core divisor does so infinitely often.
Its lost valuation is visible in every finite part of the limiting support.
The core-hitting distinction is due to @DPS0340.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem core_hit_prime {p r c : ℕ} (hc : Odd c)
    (hit : ¬Nat.Coprime (1+p) c ∨ ¬Nat.Coprime (1+r) c) :
    ∃ t ∈ c.primeFactors, t ∣ 1+p ∨ t ∣ 1+r := by
  have aux (n : ℕ) (h : ¬Nat.Coprime n c) : ∃ t ∈ c.primeFactors, t ∣ n := by
    obtain ⟨t,ht,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd n c ≠ 1 from h)
    have tc := hd.trans (Nat.gcd_dvd_right n c)
    exact ⟨t,Nat.mem_primeFactors.mpr ⟨ht,tc,hc.pos.ne'⟩,hd.trans (Nat.gcd_dvd_left n c)⟩
  rcases hit with h | h
  · obtain ⟨t,hm,hd⟩ := aux _ h
    exact ⟨t,hm,Or.inl hd⟩
  · obtain ⟨t,hm,hd⟩ := aux _ h
    exact ⟨t,hm,Or.inr hd⟩

theorem shifted_core_factor_uses_capacity {a c t k : ℕ} {S D : Finset ℕ} (H : Completion a c S)
    (hD : D ⊆ S) (hk : k ∈ S) (outside : k ∉ D) (pr : t.Prime) (odd : t ≠ 2)
    (tc : t ∣ c) (ts : t ∣ 1+k) : (sigma c*shifts D).factorization t < c.factorization t := by
  have sub := Finset.insert_subset hk hD
  have nz : sigma c*shifts (insert k D) ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have nz' : sigma c*shifts D ≠ 0 := by
    apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
  have hsp : 0 < supportProd S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  have hc := H.core_pos
  have up := (Nat.factorization_le_iff_dvd nz (by positivity)).mpr (forcedProduct_dvd H sub) t
  rw [odd_valuation H odd,if_neg (fun h => (H.primes t h).2 tc),Nat.add_zero] at up
  have hs : sigma c * shifts (insert k D) = (sigma c*shifts D)*(1+k) := by
    simp only [shifts,Finset.prod_insert outside]
    ring
  rw [hs,Nat.factorization_mul nz' (by omega),Finsupp.add_apply] at up
  have hp := pr.factorization_pos_of_dvd (by omega : 1+k ≠ 0) ts
  omega

theorem recurring_shift_prime_deficit {c t : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (hc : Odd c) (members : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (hg : Tendsto (fun n => min (p n) (r n)) atTop atTop) (hs : SupportStabilizes S L)
    (ht : t ∈ c.primeFactors) (often : ∃ᶠ n in atTop, t ∣ 1+p n ∨ t ∣ 1+r n) :
    ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → (sigma c*shifts D).factorization t < c.factorization t := by
  obtain ⟨pt,tc,_⟩ := Nat.mem_primeFactors.mp ht
  have odd : t ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr tc)
  intro D hD
  have large := hg.eventually (eventually_gt_atTop (D.sup id))
  obtain ⟨n,hitAt,sub,lo⟩ := (often.and_eventually ((stable_finite_subset hs hD).and large)).exists
  have away (k : ℕ) (hk : min (p n) (r n) ≤ k) : k ∉ D := by
    intro hm
    exact (lo.trans_le hk).not_ge (Finset.le_sup (f := id) hm)
  rcases hitAt with hp | hr
  · exact shifted_core_factor_uses_capacity (H n) sub (members n).1 (away _ (min_le_left ..)) pt odd tc hp
  · exact shifted_core_factor_uses_capacity (H n) sub (members n).2 (away _ (min_le_right ..)) pt odd tc hr

theorem core_hit_deficit {c : ℕ} {a p r : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (H : ∀ n, Completion (a n) c (S n)) (hc : Odd c) (members : ∀ n, p n ∈ S n ∧ r n ∈ S n)
    (hit : ∀ n, ¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)
    (hg : Tendsto (fun n => min (p n) (r n)) atTop atTop) (hs : SupportStabilizes S L) :
    ∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
      (sigma c*shifts D).factorization t < c.factorization t := by
  classical
  have ex : ∃ᶠ n in atTop, ∃ t ∈ c.primeFactors, t ∣ 1+p n ∨ t ∣ 1+r n :=
    (Eventually.of_forall fun n => core_hit_prime hc (hit n)).frequently
  obtain ⟨t,ht,often⟩ := (frequently_exists_finset c.primeFactors).mp ex
  exact ⟨t,ht,recurring_shift_prime_deficit H hc members hg hs ht often⟩

end Erdos1052.ForcedCore
