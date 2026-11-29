import research.erdos1052.SeedCountBridge
import research.erdos1052.SmoothExponents
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1

/-!
# Two ways an infinite Mersenne support forces large prime pairs

@Progren bounded the number of Mersenne members using the seed count,
the prime divisors of the core divisor sum, and total shift branching.
@DPS0340 counted branching exactly by the smaller simple children of
forks. No seed prime can also be a shift child, by the balance. Hence one
prime-counting term suffices to count both the small pure seeds and the
small fork children. In a stabilized infinite Mersenne support, arbitrarily
large pure seed pairs or large pairs in a single shift must result.
The other registered pair bounds then exclude this limiting configuration.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

def LargeShiftPair (S : Finset ℕ) (B : ℕ) : Prop :=
  ∃ v ∈ S, ∃ p ∈ S, ∃ r ∈ S, B<p ∧ p<r ∧ p*r ∣ 1+v

private def smallerShiftChildren (S : Finset ℕ) : Finset ℕ :=
  S.filter fun p => ∃ v ∈ S, ∃ r ∈ S, p<r ∧ p*r ∣ 1+v

private theorem seed_prime_not_shift_child {a c p v : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (ps : p ∈ seedSupport a S) (vs : v ∈ S) :
    ¬p ∣ 1+v := by
  obtain ⟨pm,seed⟩ := Finset.mem_filter.mp ps
  have H := D.completion hc
  have budget := seed_odd_budget H (D := {v}) (Finset.singleton_subset_iff.mpr vs)
    seed (H.primes p pm).1 (D.not_two p pm)
  rw [if_neg (H.primes p pm).2] at budget
  intro hit
  apply budget
  simp only [shifts,Finset.prod_singleton]
  change p^2 ∣ p*sigma c*(1+v)
  rw [pow_two]
  exact Nat.mul_dvd_mul (dvd_mul_right p (sigma c)) hit

theorem bounded_shift_pairs_bound_branching {c a B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (none : ¬LargeShiftPair S B) :
    (∑ v ∈ S, ((S.filter (fun p => p ∣ 1+v)).card-1)) ≤ Nat.primeCounting B := by
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.branching_sum_eq_nonmax_children_card
    (by have := D.exponent; omega) hc D.primes D.balance,← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨pm,v,vm,r,rm,lt,div⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun big => none ⟨v,vm,p,pm,r,rm,big,lt,div⟩,(D.primes p pm).1⟩

theorem mersenne_count_without_large_pairs {c a B : ℕ} {S : Finset ℕ}
    (D : SeedSupportData c a S) (hc : Odd c) (hB : 3≤B)
    (pure : ∀ p r, PureSeedExample c a S p r → min p r ≤ B) (fork : ¬LargeShiftPair S B) :
    (terminalSet S).card + oddFactorCount (Nat.gcd c (2^a+1)) ≤
      Nat.primeCounting B+1+remainingCoreFactors c+(sigma c).primeFactors.card := by
  classical
  let P := pureSeedSupport c a S
  let U := P.filter (fun p => ¬B<p)
  let F := smallerShiftChildren S
  have disj : Disjoint U F := by
    apply Finset.disjoint_left.mpr
    intro p pu pf
    obtain ⟨pm,v,vm,r,rm,_,div⟩ := Finset.mem_filter.mp pf
    have seed := (Finset.mem_filter.mp (Finset.mem_filter.mp pu).1).1
    exact seed_prime_not_shift_child D hc seed vm ((dvd_mul_right p r).trans div)
  have small : U ∪ F ⊆ Nat.primesLE B := by
    intro p hp
    rcases Finset.mem_union.mp hp with pu | pf
    · obtain ⟨ps,le⟩ := Finset.mem_filter.mp pu
      have pm := (Finset.mem_filter.mp (Finset.mem_filter.mp ps).1).1
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt le,(D.primes p pm).1⟩
    · obtain ⟨pm,v,vm,r,rm,lt,div⟩ := Finset.mem_filter.mp pf
      exact Nat.mem_primesLE.mpr ⟨le_of_not_gt fun big => fork ⟨v,vm,p,pm,r,rm,big,lt,div⟩,(D.primes p pm).1⟩
  have cap := Finset.card_le_card small
  rw [Finset.card_union_of_disjoint disj,Nat.primesLE_card_eq_primeCounting] at cap
  have one := at_most_one_pure_seed_above_bound D hc hB pure
  have split : (P.filter (B<·)).card+U.card=P.card :=
    Finset.card_filter_add_card_filter_not (s := P) (fun p => B<p)
  have seeds := seed_count_le_pure_count_add_core (D.completion hc) hc
  have pos : 0<a := by have := D.exponent; omega
  have count := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.mersenne_count_le pos hc D.primes D.balance
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.branching_sum_eq_nonmax_children_card
    pos hc D.primes D.balance] at count
  have incl : terminalSet S ⊆ S.filter (fun q => ordCompl[2] (1+q)=1) := by
    intro q hq
    obtain ⟨qs,k,eq⟩ := mem_terminalSet.mp hq
    exact Finset.mem_filter.mpr ⟨qs,eq ▸ Nat.ordCompl_self_pow Nat.prime_two⟩
  have low := Finset.card_le_card incl
  change _ ≤ (seedSupport a S).card+(sigma c).primeFactors.card+F.card at count
  change _ ≤ P.card+_ at seeds
  change (P.filter (B<·)).card ≤ 1 at one
  omega

theorem infinite_mersennes_force_large_pairs {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ} {L : Set ℕ}
    (D : ∀ n, SeedSupportData c (a n) (S n)) (hc : Odd c)
    (stable : SupportStabilizes S L) (many : (mersenneSupport L).Infinite) {B : ℕ} (hB : 3≤B) :
    ∀ᶠ n in atTop, (∃ p r, PureSeedExample c (a n) (S n) p r ∧ B < min p r) ∨ LargeShiftPair (S n) B := by
  let K := Nat.primeCounting B+1+remainingCoreFactors c+(sigma c).primeFactors.card
  obtain ⟨T,sub,card⟩ := many.exists_subset_card_eq (K+1)
  have into : (T : Set ℕ) ⊆ L := fun q hq => (sub hq).1
  filter_upwards [stable_finite_subset stable into] with n hn
  have term : T ⊆ terminalSet (S n) := fun q hq => mem_terminalSet.mpr ⟨hn hq,(sub hq).2⟩
  have lb := Finset.card_le_card term
  by_contra none
  have pure (p r : ℕ) (w : PureSeedExample c (a n) (S n) p r) : min p r ≤ B :=
    le_of_not_gt fun big => none (Or.inl ⟨p,r,w,big⟩)
  have cnt := mersenne_count_without_large_pairs (D n) hc hB pure (fun f => none (Or.inr f))
  change _ ≤ K at cnt
  omega

theorem registered_shift_pairs_imply_branching
    (shift : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H2 := by
  intro c hc powerful
  obtain ⟨B,bound⟩ := shift c hc powerful
  refine ⟨Nat.primeCounting B,?_⟩
  intro a S b u ha sz sub pr bal
  let D : SeedSupportData c a S := ⟨ha,sz,sub,pr,bal⟩
  apply bounded_shift_pairs_bound_branching D hc
  rintro ⟨v,vm,p,pm,r,rm,big,lt,div⟩
  have cap := bound a S ha sz sub pr bal v vm p r (pr p pm).1 (pr r rm).1 div
  exact big.not_ge ((min_eq_left lt.le) ▸ cap)

theorem pure_and_shift_pair_bounds_exclude_infinite_mersenne_case
    (pure : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2)
    (shift : OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro c a S p r L hc powerful good stable value deficit many
  obtain ⟨B,pureCap⟩ := registered_pure_seed_examples.mp pure c hc powerful
  obtain ⟨C,shiftCap⟩ := shift c hc powerful
  have D (n : ℕ) : SeedSupportData c (a n) (S n) := by
    obtain ⟨ha,sz,range,pr,bal,_⟩ := good n
    exact ⟨ha,sz,range,pr,bal⟩
  obtain ⟨n,w⟩ := (infinite_mersennes_force_large_pairs D hc stable many (le_max_left 3 (max B C))).exists
  apply False.elim
  rcases w with ⟨x,y,ex,big⟩ | fork
  · exact big.not_ge ((pureCap (a n) (S n) x y ex).trans ((le_max_left B C).trans (le_max_right ..)))
  · obtain ⟨v,vm,x,xm,y,ym,big,lt,div⟩ := fork
    have cap := shiftCap (a n) (S n) (D n).exponent (D n).size (D n).range (D n).primes (D n).balance
      v vm x y ((D n).primes x xm).1 ((D n).primes y ym).1 div
    rw [min_eq_left lt.le] at cap
    exact big.not_ge (cap.trans ((le_max_right B C).trans (le_max_right ..)))

end Erdos1052.ForcedCore
