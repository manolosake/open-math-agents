import research.erdos1052.NextSupportPrime

/-!
# Uniform bounds at every fixed position in the sorted simple-prime support

The recursion depends only on the repeated core and the requested position.
Additional primes of arbitrarily large rank are permitted.
-/

namespace Erdos1052.ForcedCore

theorem support_factor_count {D : Finset ℕ} (pr : ∀ q ∈ D, q.Prime) :
    (supportProd D).primeFactorsList.length = D.card := by
  induction D using Finset.induction_on with
  | empty => simp [supportProd]
  | @insert q T hq ih =>
    have ht (p : ℕ) (hp : p ∈ T) := pr p (Finset.mem_insert_of_mem hp)
    have pq := pr q (Finset.mem_insert_self ..)
    have hp : 0 < supportProd T := Finset.prod_pos fun p h => (ht p h).pos
    have he : supportProd (insert q T) = q*supportProd T := by simp [supportProd, hq]
    rw [he, (Nat.perm_primeFactorsList_mul pq.ne_zero hp.ne').length_eq, List.length_append,
      Nat.primeFactorsList_prime pq, ih ht, Finset.card_insert_of_notMem hq]
    simp [Nat.add_comm]

def rankStep (c k B : ℕ) : ℕ :=
  let F := sigma c*(B+1)^k
  let e := (2*c).primeFactorsList.length+k
  2*((2*e+4)*(F*(F+2)+1))

def supportRankBound (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let B := supportRankBound c k
           max B (rankStep c k B)

theorem supportRankBound_mono (c : ℕ) : Monotone (supportRankBound c) :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

private theorem next_le_step {c k B : ℕ} {D : Finset ℕ} (hc : 0<c)
    (pr : ∀ p ∈ D, p.Prime) (sz : D.card=k) (lim : ∀ p ∈ D, p ≤ B) :
    nextSupportBound c D ≤ rankStep c k B := by
  have dp : 0 < supportProd D := Finset.prod_pos fun p h => (pr p h).pos
  have n2 : 2*c ≠ 0 := by positivity
  have he : (2*c*supportProd D).primeFactorsList.length = (2*c).primeFactorsList.length+k := by
    rw [(Nat.perm_primeFactorsList_mul n2 dp.ne').length_eq, List.length_append, support_factor_count pr, sz]
  have hs : shifts D ≤ (B+1)^k := calc
    _ ≤ ∏ _q ∈ D, (B+1) := Finset.prod_le_prod' fun q h => by have ht := lim q h; omega
    _ = _ := by simp [sz]
  have hF := Nat.mul_le_mul_left (sigma c) hs
  simp only [nextSupportBound, rankStep, he]
  gcongr

theorem bounded_initial_support {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hodd : ∀ q ∈ S, q ≠ 2) (k : ℕ) (hk : k ≤ S.card) :
    k ≤ (S.filter fun q => q ≤ supportRankBound c k).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let B := supportRankBound c k
    let B' := supportRankBound c (k+1)
    let D := S.filter fun q => q ≤ B
    let E := S.filter fun q => q ≤ B'
    have hD : D ⊆ S := Finset.filter_subset _ _
    have lm (q : ℕ) (h : q ∈ D) := (Finset.mem_filter.mp h).2
    have inc : B ≤ B' := supportRankBound_mono c (by omega)
    have hDE : D ⊆ E := fun q h => Finset.mem_filter.mpr ⟨hD h,(lm q h).trans inc⟩
    have hprev : k ≤ D.card := ih (by omega)
    by_cases more : k+1 ≤ D.card
    · exact more.trans (Finset.card_le_card hDE)
    · have eq : D.card=k := by omega
      have hT : (S\D).Nonempty := Finset.sdiff_nonempty_of_card_lt_card (by omega)
      obtain ⟨q,hq,hb⟩ := next_support_prime H hodd hD hT
      have hstep := next_le_step H.core_pos (fun p h => (H.primes p (hD h)).1) eq lm
      have hq' : q ≤ B' := (hb.trans hstep).trans (le_max_right ..)
      have hnew : insert q D ⊆ E := Finset.insert_subset
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1,hq'⟩) hDE
      have hh := Finset.card_le_card hnew
      rwa [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hq).2, eq] at hh

/-- Zero-based rank of a prime in the increasing support. -/
def supportRank (S : Finset ℕ) (p : ℕ) : ℕ := (S.filter (· < p)).card

theorem prime_le_bound_of_rank {a c p : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (hodd : ∀ q ∈ S, q ≠ 2) (hp : p ∈ S) :
    p ≤ supportRankBound c (supportRank S p+1) := by
  have hr : supportRank S p < S.card :=
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨p,hp,lt_irrefl p⟩)
  have hs := bounded_initial_support H hodd (supportRank S p+1) (by omega)
  by_contra! h
  have hsub : (S.filter fun q => q ≤ supportRankBound c (supportRank S p+1)) ⊆ S.filter (· < p) := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, ((Finset.mem_filter.mp hq).2).trans_lt h⟩
  have hle := hs.trans (Finset.card_le_card hsub)
  change supportRank S p+1 ≤ supportRank S p at hle
  omega

theorem supportRank_le_value (S : Finset ℕ) (p : ℕ) : supportRank S p ≤ p := by
  have sub : S.filter (· < p) ⊆ Finset.range p :=
    fun q h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  simpa [supportRank] using Finset.card_le_card sub

end Erdos1052.ForcedCore
