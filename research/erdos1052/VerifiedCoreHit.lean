import research.erdos1052.CoreHitDeficit
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1

/-!
# Verification of the core-hitting extraction and its two remaining cases

The structural step has a complete proof. Each restricted marked-sequence
obstruction follows back from the original registered pair bound, so the two
remaining arithmetic questions together are equivalent to that bound.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem verified_core_hitting_extraction : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H1 := by
  classical
  intro c a S p r hc data ha hg
  have comp (n : ℕ) := completion_of_balance (data n).1 hc (data n).2.1 (data n).2.2.1
  have ho (n q : ℕ) (hq : q ∈ S n) : q ≠ 2 := by
    rintro rfl
    exact ((data n).2.1 2 hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (data n).1.ne') c)
  obtain ⟨L,φ,hφ,stable,H⟩ := limiting_support_of_sequence comp ho ha
  have hg' : Tendsto (fun n => min (p (φ n)) (r (φ n))) atTop atTop := hg.comp hφ.tendsto_atTop
  have deficit := core_hit_deficit (a := a ∘ φ) (S := S ∘ φ) (p := p ∘ φ) (r := r ∘ φ)
    (fun n => comp (φ n)) hc
    (fun n => ⟨(data (φ n)).2.2.2.1,(data (φ n)).2.2.2.2.1⟩)
    (fun n => (data (φ n)).2.2.2.2.2) hg' stable
  refine ⟨L,φ,hφ,stable,H.infinite,?_,deficit,?_⟩
  · apply H.product.congr
    intro K
    unfold realAbundancy supportPrefix
    push_cast
    simp [abundance]
  · by_cases hm : (mersenneSupport L).Finite
    · exact Or.inr (finite_mersennes_force_multiple_chains hc.pos H hm)
    · exact Or.inl hm

private theorem no_escape_of_core_hitting_bound (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H1)
    (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (hc : Odd c)
    (hpow : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q)
    (good : ∀ n, let b := 2^(a n)*c
      let u := sigma b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*shifts (S n) = (2*b)*supportProd (S n) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧
      3<p n ∧ 3<r n ∧ 1<ordCompl[2] (1+p n) ∧ 1<ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) :
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop := by
  intro hg
  obtain ⟨B,hB⟩ := bound c hc hpow
  obtain ⟨n,hn⟩ := (hg.eventually (eventually_gt_atTop B)).exists
  obtain ⟨ha,card,sub,pr,bal,pm,rm,ne,dvd,p3,r3,hp,hr,hit⟩ := good n
  exact hn.not_ge (hB (a n) (S n) ha card sub pr bal (p n) (r n)
    (pr _ pm).1 (pr _ rm).1 dvd pm rm ne p3 r3 hp hr hit)

theorem core_hitting_bound_iff_two_forest_cases :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H1 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H2 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H3 := by
  constructor
  · intro h
    constructor <;> intro c a S p r L hc hpow good stable value deficit shape <;>
      exact no_escape_of_core_hitting_bound h c a S p r hc hpow good
  · rintro ⟨hM,hC⟩
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.main verified_core_hitting_extraction hM hC

end Erdos1052.ForcedCore
