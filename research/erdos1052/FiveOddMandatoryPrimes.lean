import research.erdos1052.FiveFixedSourceExclusion
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# Compulsory primes for odd binary exponent and a sole repeated odd prime 5

For odd binary exponent the binary seed already supplies 3. If a simple
prime m is absent, no shifted support prime is divisible by m. After
forcing 13, uniqueness of its contribution to 7 restricts the remaining
parent windows. In each omitted-prime case the resulting upper bound on
the unitary divisor ratio is strictly below two.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

private def oddCoreGate (m p : ℕ) : Bool :=
  decide (p=3 ∨ p%3=1) && permittedParent 1 ∅ p &&
    decide (p≤37 ∨ ¬37 ∣ p) && decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p) &&
    decide (p≠m) && decide (¬m ∣ p+1) && decide (m=13 ∨ p=13 ∨ ¬7 ∣ p+1)

private def oddMissingRows (m : ℕ) : List ParentWeight :=
  match m with
  | 13 => [
      ⟨3, 0, 1⟩, ⟨7, 6, 49/48⟩]
  | 37 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 56/51⟩, ⟨13, 3, 52/51⟩,
      ⟨19, 3, 76/75⟩, ⟨31, 1, 248/243⟩, ⟨61, 3, 244/243⟩]
  | 61 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
      ⟨19, 1, 760/729⟩, ⟨31, 9, 310/309⟩, ⟨37, 1, 740/729⟩,
      ⟨73, 9, 730/729⟩, ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩]
  | 73 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
      ⟨19, 1, 380/369⟩, ⟨31, 1, 248/243⟩, ⟨37, 9, 370/369⟩,
      ⟨61, 3, 244/243⟩, ⟨79, 1, 1264/1251⟩, ⟨103, 3, 412/411⟩,
      ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨313, 3, 1252/1251⟩]
  | 103 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 2366/2187⟩, ⟨13, 16, 2197/2187⟩,
      ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
      ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
      ⟨313, 3, 1252/1251⟩, ⟨337, 1, 4381/4374⟩, ⟨397, 12, 5161/5160⟩,
      ⟨487, 9, 4870/4869⟩, ⟨673, 12, 8749/8748⟩]
  | 127 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
      ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
      ⟨103, 3, 412/411⟩, ⟨157, 1, 1256/1251⟩, ⟨199, 1, 2587/2580⟩,
      ⟨313, 3, 1252/1251⟩, ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
  | 157 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
      ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 3, 316/315⟩,
      ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨199, 1, 2587/2580⟩,
      ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩]
  | 199 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 448/411⟩, ⟨13, 6, 416/411⟩,
      ⟨19, 1, 760/729⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 740/729⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 9, 730/729⟩, ⟨79, 1, 1264/1251⟩,
      ⟨103, 3, 412/411⟩, ⟨127, 9, 1270/1269⟩, ⟨157, 1, 1256/1251⟩,
      ⟨313, 3, 1252/1251⟩, ⟨487, 9, 4870/4869⟩]
  | 313 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
      ⟨19, 1, 30400/29169⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 29600/29169⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 12, 29200/29169⟩, ⟨79, 1, 1975/1962⟩,
      ⟨103, 7, 8240/8229⟩, ⟨127, 12, 50800/50769⟩, ⟨157, 24, 3925/3924⟩,
      ⟨199, 1, 2587/2580⟩, ⟨397, 12, 5161/5160⟩, ⟨487, 9, 4870/4869⟩,
      ⟨499, 1, 7984/7971⟩, ⟨823, 9, 8230/8229⟩, ⟨997, 1, 7976/7971⟩,
      ⟨1249, 3, 4996/4995⟩, ⟨1279, 1, 20464/20451⟩, ⟨1459, 1, 29180/29169⟩,
      ⟨1993, 3, 7972/7971⟩, ⟨1999, 3, 7996/7995⟩, ⟨2539, 1, 50780/50769⟩,
      ⟨2557, 1, 20456/20451⟩, ⟨2917, 9, 29170/29169⟩, ⟨5023, 9, 50230/50229⟩,
      ⟨5077, 9, 50770/50769⟩, ⟨5113, 3, 20452/20451⟩, ⟨6907, 9, 69070/69069⟩]
  | 499 => [
      ⟨3, 0, 1⟩, ⟨7, 1, 8960/8229⟩, ⟨13, 7, 640/633⟩,
      ⟨19, 1, 30400/29169⟩, ⟨31, 1, 4960/4869⟩, ⟨37, 1, 29600/29169⟩,
      ⟨61, 7, 4880/4869⟩, ⟨73, 12, 29200/29169⟩, ⟨79, 1, 10112/10011⟩,
      ⟨103, 7, 8240/8229⟩, ⟨127, 12, 17780/17769⟩, ⟨157, 1, 10048/10011⟩,
      ⟨199, 1, 2587/2580⟩, ⟨313, 6, 10016/10011⟩, ⟨397, 12, 5161/5160⟩,
      ⟨487, 9, 4870/4869⟩, ⟨823, 9, 8230/8229⟩, ⟨1249, 3, 4996/4995⟩,
      ⟨1459, 1, 29180/29169⟩, ⟨1999, 3, 7996/7995⟩, ⟨2503, 3, 10012/10011⟩,
      ⟨2539, 1, 17773/17769⟩, ⟨2917, 9, 29170/29169⟩, ⟨5077, 6, 35539/35538⟩]
  | _ => []

private def testedPrimes : List ℕ := [13, 37, 61, 73, 103, 127, 157, 199, 313, 499]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem odd_missing_certificates (m : ℕ) (hm : m ∈ testedPrimes) :
    seededProfileOK {3} (oddCoreGate m) (oddMissingRows m) = true ∧
    (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
      ((abundance 3*profileWeight (oddMissingRows m) 3)*
      fiveFilteredRootRectangle (fun p => decide (p≠m)) (oddMissingRows m)/(1-fiveRootTailLoss)) < 2 := by
  simp only [testedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem odd_core_member {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (a_min : 20≤a) (e_min : 41≤e)
    {m : ℕ} (hm : m ∈ testedPrimes) (given13 : m=13 ∨ 13 ∈ P) : m ∈ P := by
  by_contra absent
  have specs : m.Prime ∧ m≠2 ∧ m ∉ ({5} : Finset ℕ) := by
    simp only [testedPrimes, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨close, _, unique, noShift, _, _, _, _⟩ := facts prime (hK5 e) balance
  have blocked3 := noShift 3 (by decide) (by decide) (by decide)
    (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  obtain ⟨checked,gap⟩ := odd_missing_certificates m hm
  apply five_filtered_seeded_profile_balance_impossible checked gap a_min e_min prime balance _
    (fun p hp => decide_eq_true (fun eq => absent (eq ▸ hp))) _
  · intro p hp
    have pp := (prime p hp).1
    have gate (d : ℕ) (hd : 2≤d) : p≤d ∨ ¬d ∣ p := by
      by_cases le : p≤d
      · exact Or.inl le
      · refine Or.inr fun div => ?_
        rcases (Nat.dvd_prime pp).mp div with one | eq <;> omega
    have mod3 : p=3 ∨ p%3=1 := by
      by_cases eq : p=3
      · exact Or.inl eq
      have nzero : p%3 ≠ 0 := fun z => eq
        (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero z)).symm)
      have no3 := blocked3 p hp
      exact Or.inr (by omega)
    have seven : m=13 ∨ p=13 ∨ ¬7 ∣ p+1 := by
      rcases given13 with eq | h13
      · exact Or.inl eq
      · refine Or.inr (or_iff_not_imp_left.mpr fun ne div => ne ?_)
        exact unique 7 (by decide) (by decide) (by decide) p hp 13 h13 div (by decide)
    simp only [oddCoreGate, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨mod3, permittedParent_of_prime pp pp.not_dvd_one (by simp)⟩,
      gate 37 (by decide)⟩,gate 41 (by decide)⟩,gate 43 (by decide)⟩,
      fun eq => absent (eq ▸ hp)⟩,fun div => absent (close m specs.1 specs.2.1 specs.2.2 p hp div)⟩,seven⟩
  · intro p hp r hr
    have eq := Finset.mem_singleton.mp hr
    subst r
    simpa only [Nat.add_comm 1 p] using blocked3 p hp

/-- Every large odd binary exponent forces fifteen specified simple primes. -/
theorem five_odd_mandatory_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (a_min : 20≤a) (e_min : 41≤e) :
    ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ) ⊆ P := by
  have h13 : 13 ∈ P := odd_core_member prime balance odd a_min e_min (by decide) (Or.inl rfl)
  have forced (m : ℕ) (hm : m ∈ testedPrimes) : m ∈ P :=
    odd_core_member prime balance odd a_min e_min hm (Or.inr h13)
  obtain ⟨close, seed, _, _, _, _, _, _⟩ := facts prime (hK5 e) balance
  have h3 := seed 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have h7 := close 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h19 := close 19 (by decide) (by decide) (by decide) 37 (forced 37 (by decide)) (by decide)
  have h31 := close 31 (by decide) (by decide) (by decide) 61 (forced 61 (by decide)) (by decide)
  have h79 := close 79 (by decide) (by decide) (by decide) 157 (forced 157 (by decide)) (by decide)
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | assumption | exact forced _ (by decide)

/-- The same fifteen primes divide n to the first power in the sole-repeated-5 case. -/
theorem five_unitary_odd_mandatory_primes {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (odd : Odd (padicValNat 2 n)) (a_min : 20≤padicValNat 2 n) (e_min : 41≤n.factorization 5) :
    ∀ q ∈ ({3,7,13,19,31,37,61,73,79,103,127,157,199,313,499} : Finset ℕ),
      q ∈ n.primeFactors ∧ n.factorization q = 1 := by
  obtain ⟨prime, _, balance⟩ := setup perfect repeated
  intro q hq
  have hs := five_odd_mandatory_primes prime balance odd a_min e_min hq
  have erase := (Finset.mem_filter.mp hs).1
  have mem := Finset.mem_of_mem_erase erase
  have q2 := Finset.ne_of_mem_erase erase
  have q5 : q≠5 := fun eq => (Finset.mem_filter.mp hs).2 (Finset.mem_singleton.mpr eq)
  have pq := Nat.prime_of_mem_primeFactors mem
  have pos := pq.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  refine ⟨mem,?_⟩
  by_contra ne
  exact q5 ((repeated q).mp ⟨pq,q2,(pq.pow_dvd_iff_le_factorization perfect.2.ne').mpr (by omega)⟩)

end Erdos1052.ForcedCore
