import research.erdos1052.CoreSeedBudget
import Mathlib.NumberTheory.PrimeCounting

/-!
# Counting and constructing witnesses for the registered pure seed bound

The upstream hypotheses on the unmarked support are packaged without
any changes. The squarefree residue and coprimality conditions for a
selected pair follow from @DPS0340's registered shift-child theorem.
-/

namespace Erdos1052.ForcedCore

structure SeedSupportData (c a : ℕ) (S : Finset ℕ) : Prop where
  exponent : 5 ≤ a
  size : 4 ≤ S.card
  range : S ⊆ Finset.Icc 3 (sigma (2^a*c))
  primes : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c
  balance : sigma (2^a*c)*shifts S = (2*(2^a*c))*supportProd S

theorem SeedSupportData.completion {c a : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) : Completion a c S :=
  completion_of_balance (by have := D.exponent; omega) hc D.primes D.balance

theorem SeedSupportData.not_two {c a : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S)
    (q : ℕ) (hq : q ∈ S) : q ≠ 2 := by
  have := (Finset.mem_Icc.mp (D.range hq)).1
  omega

theorem pure_example_of_distinct_seeds {c a p r : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S)
    (hc : Odd c) (pm : p ∈ pureSeedSupport c a S) (rm : r ∈ pureSeedSupport c a S)
    (ne : p ≠ r) (p3 : 3<p) (r3 : 3<r) : PureSeedExample c a S p r := by
  obtain ⟨ps,pc⟩ := Finset.mem_filter.mp pm
  obtain ⟨rs,rc⟩ := Finset.mem_filter.mp rm
  obtain ⟨pS,pd⟩ := Finset.mem_filter.mp (show p ∈ seedSupport a S from ps)
  obtain ⟨rS,rd⟩ := Finset.mem_filter.mp (show r ∈ seedSupport a S from rs)
  have pp := (D.primes p pS).1
  have rp := (D.primes r rS).1
  have pair := (Nat.coprime_primes pp rp).mpr ne |>.mul_dvd_of_dvd_of_dvd pd rd
  have hp := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.one_lt_ordCompl_two_of_dvd_two_pow_add_one pp p3 pd
  have hr := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.one_lt_ordCompl_two_of_dvd_two_pow_add_one rp r3 rd
  have good := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.shift_children_escaping_props
    (by have := D.exponent; omega : 0<a) hc D.primes D.balance pair pS rS ne pc rc
  exact ⟨D.exponent,D.size,fun q hq =>
    ⟨(Finset.mem_Icc.mp (D.range hq)).1,(Finset.mem_Icc.mp (D.range hq)).2,D.primes q hq⟩,
    D.balance,pp,rp,pair,pS,rS,ne,p3,r3,hp,hr,pc,rc,good⟩

theorem pure_pair_of_large_card {c a B : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S)
    (hc : Odd c) (hB : 3 ≤ B)
    (many : 1 < ((pureSeedSupport c a S).filter (B<·)).card) :
    ∃ p r : ℕ, PureSeedExample c a S p r ∧ B < min p r := by
  obtain ⟨p,hp,r,hr,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨pm,pbig⟩ := Finset.mem_filter.mp hp
  obtain ⟨rm,rbig⟩ := Finset.mem_filter.mp hr
  exact ⟨p,r,pure_example_of_distinct_seeds D hc pm rm ne (hB.trans_lt pbig) (hB.trans_lt rbig),
    lt_min pbig rbig⟩

theorem pure_seeds_below_cutoff {c a : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S) (B : ℕ) :
    ((pureSeedSupport c a S).filter (fun q => ¬ B<q)).card ≤ Nat.primeCounting B := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hq
  have sub : pureSeedSupport c a S ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  exact Nat.mem_primesLE.mpr ⟨by omega,(D.primes q (sub mem)).1⟩

theorem at_most_one_pure_seed_above_bound {c a B : ℕ} {S : Finset ℕ} (D : SeedSupportData c a S)
    (hc : Odd c) (hB : 3≤B) (bound : ∀ p r, PureSeedExample c a S p r → min p r ≤ B) :
    ((pureSeedSupport c a S).filter (B<·)).card ≤ 1 := by
  by_contra! many
  obtain ⟨p,r,w,big⟩ := pure_pair_of_large_card D hc hB many
  exact big.not_ge (bound p r w)

theorem many_exponent_divisors_force_pure_pair {c a B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3 ≤ B)
    (many : oddFactorCount c + Nat.primeCounting B + 1 <
      (ordCompl[2] a).divisors.card + oddFactorCount (Nat.gcd c (sigma c))) :
    ∃ p r : ℕ, PureSeedExample c a S p r ∧ B < min p r := by
  let U := pureSeedSupport c a S
  have small : (U.filter (fun q => ¬ B<q)).card ≤ Nat.primeCounting B := pure_seeds_below_cutoff D B
  have split := Finset.card_filter_add_card_filter_not (s := U) (fun q => B<q)
  have budget := seed_divisor_count_le_pure_seeds (D.completion hc) (by have := D.exponent; omega) hc D.not_two
  change _ ≤ oddFactorCount c+U.card at budget
  apply pure_pair_of_large_card D hc hB
  change 1 < (U.filter (B<·)).card
  omega

theorem registered_pure_bound_controls_divisor_count
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2) {c : ℕ}
    (hc : Odd c) (powerful : ∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) :
    ∃ U : ℕ, ∀ a S, SeedSupportData c a S → (ordCompl[2] a).divisors.card ≤ U := by
  obtain ⟨b,bound⟩ := registered_pure_seed_examples.mp h c hc powerful
  let B := max 3 b
  refine ⟨oddFactorCount c+Nat.primeCounting B+1,?_⟩
  intro a S D
  by_contra! greater
  have many : oddFactorCount c + Nat.primeCounting B + 1 <
      (ordCompl[2] a).divisors.card + oddFactorCount (Nat.gcd c (sigma c)) := by omega
  obtain ⟨p,r,ex,large⟩ := many_exponent_divisors_force_pure_pair D hc (le_max_left ..) many
  exact large.not_ge ((bound a S p r ex).trans (le_max_right ..))

end Erdos1052.ForcedCore
