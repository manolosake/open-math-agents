import research.erdos1052.ForestOddDenominator
import research.erdos1052.IntegerChainWindows
import research.erdos1052.PureSeedCounts
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1

/-!
# Finite witnesses for the registered multiple-chain obstruction

For the actual limiting support of H3 the odd denominator exceeds one
and contains the deficient core prime. All finite integer tests must
hold, and at every independent cut one multiplier is bounded by the
other current primes. A finite separation theorem for pure prime chains
would therefore imply the registered H3. The separation theorem for
arbitrary finite families is an open hypothesis here.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem BinaryRayCover.stable_data_support {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (R : BinaryRayCover L) (hc : Odd c) (data : ∀ n, SeedSupportData c (a n) (S n))
    (hs : SupportStabilizes S L)
    (value : Tendsto (fun k => realAbundancy (supportPrefix L k)) atTop (𝓝 (coreLimit c))) :
    LimitingSupport c L := by
  classical
  have comp (n : ℕ) := (data n).completion hc
  have pr (p : ℕ) (hp : p ∈ L) : p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c := by
    obtain ⟨n,hm⟩ := (hs p).exists
    have ps := hm.mpr hp
    exact ⟨((comp n).primes p ps).1,(data n).not_two p ps,((comp n).primes p ps).2⟩
  obtain ⟨i,hi⟩ := R.nonempty
  have inc := chain_strictMono (fun n => (pr _ (R.ray_mem hi n)).1)
    (fun n => (R.steps i hi n).1) (fun n => (R.steps i hi n).2)
  have sub : Set.range (R.Q i) ⊆ L := by rintro _ ⟨n,rfl⟩; exact R.ray_mem hi n
  exact ⟨(Set.infinite_range_of_injective inc.injective).mono sub,pr,
    fun _ mem => stable_strict_ratio comp hs mem,
    fun _ mem _ prime odd core div => stable_forced_prime comp hs mem prime odd core div,
    fun _ mem _ odd => stable_odd_capacity comp hs mem odd,value⟩

theorem BinaryRayCover.windows_at_deficit {c t : ℕ} {L : Set ℕ} (R : BinaryRayCover L)
    (hc : Odd c) (H : LimitingSupport c L) (ht : t ∈ c.primeFactors)
    (deficit : (sigma c*shifts R.firstSet).factorization t < c.factorization t) :
    ∃ b T : ℕ, 1<T ∧ Odd T ∧ T ∣ c*supportProd R.D ∧ t ∣ T ∧
      (∀ k : ℕ → ℕ, chainProductWindow R.I R.Q R.e (2^b) T k) ∧
      ∀ k : ℕ → ℕ, ∃ i ∈ R.I,
        2^(R.e i (k i)) ≤ 2*T*R.I.card*∏ j ∈ R.I.erase i, R.Q j (k j) := by
  obtain ⟨b,T,tp,odd,td,_,_,_,val,ratio⟩ := R.normalized_product_odd_denominator hc H
  have divides : t ∣ T := by
    by_contra no
    have exactVal := val t ht
    rw [Nat.factorization_eq_zero_of_not_dvd no] at exactVal
    omega
  have big := (Nat.prime_of_mem_primeFactors ht).one_lt.trans_le (Nat.le_of_dvd tp divides)
  have hq (i : ℕ) (hi : i ∈ R.I) (n : ℕ) := (H.primes _ (R.ray_mem hi n)).1.one_lt
  have eq : (∏ i ∈ R.I, normalizedChainLimit (R.Q i) (R.e i)) = ((2^b:ℕ):ℝ)/T := by
    simpa using ratio
  exact ⟨b,T,big,odd,td,divides,
    normalized_chain_product_window R.I R.nonempty R.Q R.e hq (fun i hi n => (R.steps i hi n).1)
      (fun i hi n => (R.steps i hi n).2) (2^b) T tp eq,
    rational_chain_product_has_bounded_jump R.I R.nonempty R.Q R.e hq
      (fun i hi n => (R.steps i hi n).1) (fun i hi n => (R.steps i hi n).2) (2^b) T tp eq⟩

/-- Sufficiency of a finite integer witness for disjoint infinite prime
rays. Only families with the all-cut jump bound need be separated. -/
theorem registered_chain_case_of_finite_window_separation
    (separate : ∀ (I : Finset ℕ) (q e : ℕ → ℕ → ℕ) (b T : ℕ),
      2 ≤ I.card → 1<T → Odd T →
      (∀ i ∈ I, ∀ n, (q i n).Prime ∧ q i n ≠ 2) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (q i)) (Set.range (q j))) →
      (∀ i ∈ I, ∀ n, 0<e i n ∧ q i (n+1)+1=2^(e i n)*q i n) →
      (∀ k : ℕ → ℕ, ∃ i ∈ I, 2^(e i (k i)) ≤ 2*T*I.card*∏ j ∈ I.erase i, q j (k j)) →
      ∃ n : ℕ, ¬chainProductWindow I q e (2^b) T (fun _ => n)) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H3 := by
  classical
  intro c a S p r L hc _ good stable value deficit shape _
  obtain ⟨I,D,Q,e,card,cover,outside,apart,steps⟩ := shape
  let R : BinaryRayCover L := ⟨I,D,Q,e,Finset.card_pos.mp (by omega),cover,outside,apart,steps⟩
  have data (n : ℕ) : SeedSupportData c (a n) (S n) :=
    ⟨(good n).1,(good n).2.1,(good n).2.2.1,(good n).2.2.2.1,(good n).2.2.2.2.1⟩
  have val : Tendsto (fun k => realAbundancy (supportPrefix L k)) atTop (𝓝 (coreLimit c)) := by
    apply value.congr
    intro n
    unfold realAbundancy supportPrefix
    push_cast
    simp [abundance]
  have H := R.stable_data_support hc data stable val
  obtain ⟨t,ht,slack⟩ := deficit
  obtain ⟨b,T,big,odd,_,_,windows,jumps⟩ := R.windows_at_deficit hc H ht (slack R.firstSet R.firstSet_mem)
  have pr (i : ℕ) (hi : i ∈ I) (n : ℕ) : (Q i n).Prime ∧ Q i n ≠ 2 :=
    ⟨(H.primes _ (R.ray_mem hi n)).1,(H.primes _ (R.ray_mem hi n)).2.1⟩
  obtain ⟨n,fail⟩ := separate I Q e b T card big odd pr apart steps jumps
  exact fail (windows (fun _ => n))

end Erdos1052.ForcedCore
