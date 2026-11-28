import research.erdos1052.SeedBlocks

/-!
# Restrictions on the exponent imposed by the registered pure pair bound

Let R be the number of odd core factors, with multiplicity, after removing
the copies taken by the core's own divisor sum. At a fixed core where pure
pairs are bounded, all sufficiently large admissible exponents have at
most R+1 odd prime factors, counted with multiplicity. At exactly R+1,
their power-of-two part is also bounded. The cutoff is explicit in a bound
for the smaller marked seed.
-/

namespace Erdos1052.ForcedCore

def remainingCoreFactors (c : ℕ) : ℕ :=
  oddFactorCount c - oddFactorCount (Nat.gcd c (sigma c))

private theorem exponent_odd_factors {a : ℕ} (ha : 0<a) :
    let m := ordCompl[2] a
    m.primeFactorsList.prod=m ∧ ∀ q ∈ m.primeFactorsList, 1<q ∧ Odd q := by
  intro m
  have pos := Nat.ordCompl_pos 2 ha.ne'
  have odd : Odd m := Nat.not_even_iff_odd.mp fun h => Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    (even_iff_two_dvd.mp h)
  exact ⟨Nat.prod_primeFactorsList pos.ne',fun q hq =>
    ⟨(Nat.prime_of_mem_primeFactorsList hq).one_lt,odd.of_dvd_nat (Nat.dvd_of_mem_primeFactorsList hq)⟩⟩

theorem split_odd_exponent_factors {a t : ℕ} (ha : 0<a)
    (more : t < (ordCompl[2] a).primeFactorsList.length) :
    ∃ (d : ℕ) (ks : List ℕ), 0<d ∧ ks.length=t ∧ a=d*ks.prod ∧
      (∀ p ∈ ks, 1<p ∧ Odd p) ∧ a ≤ d^(t+1) := by
  let m := ordCompl[2] a
  let f := m.primeFactorsList
  let ks := f.take t
  let rest := f.drop t
  let d := 2^(a.factorization 2)*rest.prod
  have data := exponent_odd_factors ha
  have restpos : 0<rest.prod := List.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop (show p ∈ f.drop t from hp))).pos
  have dp : 0<d := Nat.mul_pos (by positivity) restpos
  have len : ks.length=t := List.length_take_of_le more.le
  have join : ks++rest=f := List.take_append_drop t f
  have decomp : a=d*ks.prod := by
    have mult := congrArg List.prod join
    rw [List.prod_append] at mult
    calc
      a = 2^(a.factorization 2)*m := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
      _ = 2^(a.factorization 2)*(ks.prod*rest.prod) := by rw [mult]; exact congrArg _ data.1.symm
      _ = _ := by dsimp [d]; ring
  have sorted : (ks++rest).Pairwise (· ≤ ·) := join ▸ (Nat.primeFactorsList_sorted m).pairwise
  have nonempty : 0<rest.length := by
    change 0 < (f.drop t).length
    rw [List.length_drop]
    exact Nat.sub_pos_of_lt more
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos nonempty
  have xd : x≤d := (Nat.le_of_dvd restpos (List.dvd_prod hx)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have small : ks.prod ≤ d^t := len ▸ ks.prod_le_pow_card d (fun p hp =>
    ((List.pairwise_append.mp sorted).2.2 p hp x hx).trans xd)
  refine ⟨d,ks,dp,len,decomp,fun p hp => data.2 p (List.mem_of_mem_take hp),?_⟩
  calc
    a = d*ks.prod := decomp
    _ ≤ d*d^t := Nat.mul_le_mul_left _ small
    _ = d^(t+1) := by rw [pow_succ,Nat.mul_comm]

theorem cofactor_bound_of_pure_pair_bound {a c B d : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B)
    (bound : ∀ p r, PureSeedExample c a S p r → min p r ≤ B)
    (ks : List ℕ) (hd : 0<d) (decomp : a=d*ks.prod) (factors : ∀ k ∈ ks, 1<k ∧ Odd k)
    (deep : remainingCoreFactors c < ks.length) :
    d ≤ (smallSeedProduct c B).log2 := by
  have seedSmall : 2^d+1 ≤ smallSeedProduct c B := by
    by_contra! large
    have room : oddFactorCount c < ks.length + oddFactorCount (Nat.gcd c (2^a+1)) +
        oddFactorCount (Nat.gcd c (sigma c)) := by unfold remainingCoreFactors at deep; omega
    obtain ⟨p,r,w,big⟩ := exponent_chain_forces_pure_pair D hc hB ks hd decomp factors large room
    exact big.not_ge (bound p r w)
  have pos := (Nat.succ_pos ((2:ℕ)^d)).trans_le seedSmall
  exact (Nat.le_log2 pos.ne').mpr ((Nat.le_succ _).trans seedSmall)

theorem pure_bound_limits_exponent_factors {a c B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B)
    (bound : ∀ p r, PureSeedExample c a S p r → min p r ≤ B)
    (rich : remainingCoreFactors c+1 < (ordCompl[2] a).primeFactorsList.length) :
    a ≤ ((smallSeedProduct c B).log2)^(remainingCoreFactors c+2) := by
  obtain ⟨d,ks,hd,len,decomp,factors,size⟩ :=
    split_odd_exponent_factors (by have := D.exponent; omega : 0<a) rich
  have deep : remainingCoreFactors c < ks.length := by omega
  exact size.trans (Nat.pow_le_pow_left (cofactor_bound_of_pure_pair_bound D hc hB bound ks hd decomp factors deep) _)

theorem pure_bound_limits_two_part {a c B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B)
    (bound : ∀ p r, PureSeedExample c a S p r → min p r ≤ B)
    (rich : remainingCoreFactors c < (ordCompl[2] a).primeFactorsList.length) :
    2^(a.factorization 2) ≤ (smallSeedProduct c B).log2 := by
  have data := exponent_odd_factors (by have := D.exponent; omega : 0<a)
  have eq : a=2^(a.factorization 2)*(ordCompl[2] a).primeFactorsList.prod := by
    rw [data.1,Nat.ordProj_mul_ordCompl_eq_self]
  exact cofactor_bound_of_pure_pair_bound D hc hB bound _ (by positivity) eq data.2 rich

theorem registered_pure_bound_exponent_profile
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ A D : ℕ, ∀ a S, SeedSupportData c a S →
      (A<a → (ordCompl[2] a).primeFactorsList.length ≤ remainingCoreFactors c+1) ∧
      (remainingCoreFactors c < (ordCompl[2] a).primeFactorsList.length → 2^(a.factorization 2) ≤ D) := by
  obtain ⟨b,hb⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  let d := (smallSeedProduct c B).log2
  refine ⟨d^(remainingCoreFactors c+2),d,?_⟩
  intro a S H
  have bound (p r : ℕ) (w : PureSeedExample c a S p r) : min p r ≤ B :=
    (hb a S p r w).trans (le_max_right ..)
  constructor
  · intro big
    by_contra! rich
    exact big.not_ge (pure_bound_limits_exponent_factors H hc (le_max_left ..) bound rich)
  · exact pure_bound_limits_two_part H hc (le_max_left ..) bound

end Erdos1052.ForcedCore
