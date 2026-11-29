import research.erdos1052.RayMultiplierSupport

/-!
# A joint bound on seed primes and prime factors of the multipliers

For every simple support prime that has a smaller simple factor in its
shift, select one such factor. These choices are injective because a
simple prime occurs only once in the unitary divisor product. On an
embedded ray we can always select the preceding ray prime. An odd prime
contributed by a seed or by a multiplier is either repeated or among the
unselected simple primes. The number of unselected primes is exactly the
number of terminal vertices.
-/

namespace Erdos1052.ForcedCore

private theorem simple_square_impossible {n r : ℕ} (nz : n≠0)
    (rp : r.Prime) (odd : r≠2) (simple : n.factorization r=1) : ¬ r^2 ∣ 2*n := by
  intro sq
  have cp := (Nat.coprime_primes rp Nat.prime_two).mpr odd
  have two := (rp.pow_dvd_iff_le_factorization nz).mp ((cp.pow_left 2).dvd_of_dvd_mul_left sq)
  omega

private theorem simple_shift_source_unique {n r s t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (odd : r≠2) (simple : n.factorization r=1)
    (hs : s ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
    (ds : r ∣ 1+s^n.factorization s) (dt : r ∣ 1+t^n.factorization t) : s=t := by
  by_contra ne
  have sub : ({s,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hs
    · exact Finset.mem_singleton.mp h ▸ ht
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair ne,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect] at pair
  apply simple_square_impossible perfect.2.ne' rp odd simple
  simpa only [pow_two] using (mul_dvd_mul ds dt).trans pair

private theorem width_of_free_children (P E : Finset ℕ) (sub : E ⊆ P)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (free : ∀ p ∈ P, (∃ c ∈ P, c ∣ p+1) → ∃ c ∈ P, c ∉ E ∧ c ∣ p+1) :
    E.card ≤ (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card := by
  classical
  let L := P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1
  let U := P \ L
  have inside : U ⊆ P := Finset.sdiff_subset
  have options : ∀ p ∈ U, ∃ c ∈ P, c ∉ E ∧ c ∣ p+1 := by
    intro p hp
    have outside := (Finset.mem_sdiff.mp hp).2
    apply free p (inside hp)
    by_contra! empty
    exact outside (Finset.mem_filter.mpr ⟨inside hp,empty⟩)
  choose! child good using options
  have inj : Set.InjOn child (↑U : Set ℕ) := by
    intro p hp q hq eq
    apply unique (child p) (good p hp).1 p (inside hp) q (inside hq) (good p hp).2.2
    exact eq ▸ (good q hq).2.2
  have selected : U.image child ⊆ P \ E := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_sdiff.mpr ⟨(good p hp).1,(good p hp).2.1⟩
  have count := Finset.card_le_card selected
  rw [Finset.card_image_of_injOn inj] at count
  have sum1 : U.card+L.card=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have sum2 := Finset.card_sdiff_add_card_eq_card sub
  change E.card≤L.card
  omega

theorem ray_seed_and_multiplier_budget {n k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    (∀ j ≤ k, f j ∈ P) → ∀ D : Finset ℕ,
      (∀ r ∈ D, r.Prime ∧ r≠2 ∧
        (r ∈ S ∨ (∃ s ∈ n.primeFactors, s ∉ P ∧ r ∣ 1+s^n.factorization s) ∨
          ∃ i < k, r ∣ m i)) →
      D.card ≤ S.card+(P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card := by
  classical
  intro S P full D data
  let E := D \ S
  have props {p : ℕ} (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := Finset.mem_filter.mp hp
  have shift {c p : ℕ} (hp : p ∈ P) (h : c ∣ p+1) : c ∣ 1+p^n.factorization p := by
    simpa only [(props hp).2.2,pow_one,Nat.add_comm 1 p] using h
  have mass {p : ℕ} (hp : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
    exact Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hp
  have regular (r : ℕ) (hr : r ∈ E) :
      (∃ s ∈ n.primeFactors, s ∉ P ∧ r ∣ 1+s^n.factorization s) ∨ ∃ i < k, r ∣ m i :=
    (data r (Finset.mem_sdiff.mp hr).1).2.2.resolve_left (Finset.mem_sdiff.mp hr).2
  have side {r i : ℕ} (h : r ∣ m i) : r ∣ f (i+1)+1 := by
    rw [edge i]
    exact h.trans (dvd_mul_right _ _)
  have child (i : ℕ) : f i ∣ f (i+1)+1 := by
    rw [edge i]
    exact dvd_mul_left _ _
  have sub : E ⊆ P := by
    intro r hr
    obtain ⟨rp,odd,_⟩ := data r (Finset.mem_sdiff.mp hr).1
    have contains : r ∣ 2*n := by
      rcases regular r hr with ⟨s,hs,_,d⟩ | ⟨i,hi,d⟩
      · exact d.trans (mass hs)
      · have hp := full (i+1) (by omega)
        exact (shift hp (side d)).trans (mass (props hp).1)
    have div := (rp.dvd_mul.mp contains).resolve_left
      (fun d => odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))
    have mem := Nat.mem_primeFactors.mpr ⟨rp,div,perfect.2.ne'⟩
    refine Finset.mem_filter.mpr ⟨mem,odd,?_⟩
    by_contra nonsimple
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨mem,odd,nonsimple⟩)
  have unique (c : ℕ) (hc : c ∈ P) (p : ℕ) (hp : p ∈ P) (z : ℕ) (hz : z ∈ P)
      (dp : c ∣ p+1) (dz : c ∣ z+1) : p=z :=
    simple_shift_source_unique perfect (Nat.prime_of_mem_primeFactors (props hc).1)
      (props hc).2.1 (props hc).2.2 (props hp).1 (props hz).1 (shift hp dp) (shift hz dz)
  have seed_blocked {r s p : ℕ} (hr : r ∈ P) (hs : s ∈ n.primeFactors) (outside : s ∉ P)
      (d : r ∣ 1+s^n.factorization s) (hp : p ∈ P) : ¬r ∣ p+1 := by
    intro dp
    have eq := simple_shift_source_unique perfect (Nat.prime_of_mem_primeFactors (props hr).1)
      (props hr).2.1 (props hr).2.2 hs (props hp).1 d (shift hp dp)
    exact outside (eq ▸ hp)
  have spine_free (i : ℕ) (hi : i<k) : f i ∉ E := by
    intro hr
    have prev := full i (by omega)
    have curr := full (i+1) (by omega)
    rcases regular (f i) hr with ⟨s,hs,outside,d⟩ | ⟨j,hj,d⟩
    · exact seed_blocked prev hs outside d curr (child i)
    · have next := full (j+1) (by omega)
      have eq := inc.injective (unique (f i) prev (f (i+1)) curr (f (j+1)) next (child i) (side d))
      have same : j=i := by omega
      subst j
      have sq : f i*f i ∣ f (i+1)+1 := by
        rw [edge i]
        exact mul_dvd_mul d (dvd_refl _)
      apply simple_square_impossible perfect.2.ne' (Nat.prime_of_mem_primeFactors (props prev).1)
        (props prev).2.1 (props prev).2.2
      rw [pow_two]
      exact (shift curr sq).trans (mass (props curr).1)
  have free (p : ℕ) (hp : p ∈ P) (has : ∃ c ∈ P, c ∣ p+1) : ∃ c ∈ P, c ∉ E ∧ c ∣ p+1 := by
    obtain ⟨c,hc,dc⟩ := has
    by_cases he : c ∈ E
    · rcases regular c he with ⟨s,hs,outside,d⟩ | ⟨i,hi,d⟩
      · exact (seed_blocked hc hs outside d hp dc).elim
      · have curr := full (i+1) (by omega)
        have eq := unique c hc p hp (f (i+1)) curr dc (side d)
        exact ⟨f i,full i (by omega),spine_free i hi,eq ▸ child i⟩
    · exact ⟨c,hc,he,dc⟩
  have count := width_of_free_children P E sub unique free
  have rest : D.card ≤ E.card+S.card := Finset.card_le_card_sdiff_add_card
  omega

end Erdos1052.ForcedCore
