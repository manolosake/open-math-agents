import research.erdos1052.FiveOddDeepShifts
import research.erdos1052.FiveDirectedRootProduct

/-!
# Necessary local tests on support primes when 313 comes from a seed

A shifted prime must respect the occupied slots and the squarefree
factorization. The tests may be repeated on its odd prime factors.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def oddFourCore : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}

def oddFourSlots : List (ℕ × ℕ) := [(7,13),(13,103),(19,37),(31,61),(37,73),(79,157),(157,313)]

def shiftedOddFactors (p : ℕ) : List ℕ :=
  (p+1).primeFactorsList.filter fun c => decide (c≠2 ∧ c≠5)

theorem shifted_odd_factors_mem {p c : ℕ} :
    c∈shiftedOddFactors p ↔ c.Prime ∧ c≠2 ∧ c≠5 ∧ c∣p+1 := by
  simp only [shiftedOddFactors,List.mem_filter,decide_eq_true_eq,
    Nat.mem_primeFactorsList (Nat.succ_ne_zero _)]
  tauto

def oddFourFloor (large : Bool) (p : ℕ) : Prop :=
  if large then 102793≤p else p=997 ∨ 12973≤p

def oddFourNode (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  decide (p.Prime ∧ (p=3 ∨ p%3=1) ∧ (85<p ∨ p∈oddFourCore) ∧ p≠missing) &&
  decide (¬3∣p+1 ∧ ¬313∣p+1) &&
  (if large then decide (499∣p+1 → 102793≤p) else decide (499∣p+1 → p=997 ∨ 12973≤p)) &&
  oddFourSlots.all (fun s => decide (p=s.2 ∨ ¬s.1∣p+1)) &&
  (shiftedOddFactors p).all (fun c => decide (c≠missing ∧ c%3=1 ∧ (85<c ∨ c∈oddFourCore) ∧ ¬c*c∣p+1))

def oddFourGate (missing : ℕ) (large : Bool) : ℕ → ℕ → Bool
  | 0, p => oddFourNode missing large p
  | n+1, p => oddFourNode missing large p &&
      (shiftedOddFactors p).all (oddFourGate missing large n)

def oddFourEdge (missing : ℕ) (large : Bool) (r p : ℕ) : Bool :=
  oddFourGate missing large 2 p && (shiftedOddFactors p).all (fun c => decide (r≤c))

def oddFourKeep (missing : ℕ) (large : Bool) (p : ℕ) : Bool :=
  if p≤30000 then oddFourGate missing large 2 p else true

set_option maxRecDepth 12000 in
theorem odd_four_gate_true {a e missing : ℕ} {large : Bool} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (odd : Odd a) (no2mod3 : ∀ p∈P, p%3≠2)
    (core : oddFourCore⊆P) (absent : missing∉P)
    (no313 : ∀ p∈P, ¬313∣p+1)
    (floor499 : ∀ p∈P, 499∣p+1 → oddFourFloor large p) :
    ∀ depth p : ℕ, p∈P → oddFourGate missing large depth p = true := by
  obtain ⟨close,_,unique,blocked,_,square,_,_⟩ := facts prime (hK5 e) balance
  have single5 {c : ℕ} (h : c≠5) : c∉({5}:Finset ℕ) := fun t => h (Finset.mem_singleton.mp t)
  have no3 := blocked 3 (by decide) (by decide) (by decide) (three_dvd_two_pow_add_one (Nat.odd_iff.mp odd))
  have small (p : ℕ) (hp : p∈P) : 85<p ∨ p∈oddFourCore := by
    by_cases le : p≤85
    · exact Or.inr ((five_odd_core_small_primes balance core p le).mp hp)
    · exact Or.inl (by omega)
  have mod3 (p : ℕ) (hp : p∈P) : p=3 ∨ p%3=1 := by
    by_cases same : p=3
    · exact Or.inl same
    have nz : p%3≠0 := fun h => same
      (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm)
    have n2 := no2mod3 p hp
    exact Or.inr (by omega)
  have next (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈shiftedOddFactors p) : c∈P := by
    obtain ⟨cp,c2,c5,div⟩ := shifted_odd_factors_mem.mp hc
    exact close c cp c2 (single5 c5) p hp div
  have slots : ∀ s∈oddFourSlots, s.1.Prime ∧ s.1≠2 ∧ s.1≠5 ∧ s.1∣s.2+1 ∧ s.2∈oddFourCore :=
    by decide +kernel
  have nodes (p : ℕ) (hp : p∈P) : oddFourNode missing large p = true := by
    have lower : (if large then decide (499∣p+1 → 102793≤p)
        else decide (499∣p+1 → p=997 ∨ 12973≤p)) = true := by
      cases large
      · change decide (499∣p+1 → p=997 ∨ 12973≤p) = true
        exact decide_eq_true (floor499 p hp)
      · change decide (499∣p+1 → 102793≤p) = true
        exact decide_eq_true (floor499 p hp)
    simp only [oddFourNode,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨⟨⟨⟨(prime p hp).1,mod3 p hp,small p hp,fun h => absent (h ▸ hp)⟩,
      no3 p hp,no313 p hp⟩,lower⟩,?_⟩,?_⟩
    · intro s hs
      obtain ⟨sp,s2,s5,div,mem⟩ := slots s hs
      refine or_iff_not_imp_right.mpr fun d => ?_
      exact unique s.1 sp s2 (single5 s5) p hp s.2 (core mem) (by simpa using d) div
    · intro c hc
      obtain ⟨cp,c2,c5,div⟩ := shifted_odd_factors_mem.mp hc
      have mem := next p hp c hc
      have diff : c≠3 := fun h => no3 p hp (h ▸ div)
      exact ⟨fun h => absent (h ▸ mem),(mod3 c mem).resolve_left diff,small c mem,
        square c cp c2 (single5 c5) p hp⟩
  intro depth
  induction depth with
  | zero => exact nodes
  | succ depth ih =>
    intro p hp
    simp only [oddFourGate,Bool.and_eq_true,List.all_eq_true]
    exact ⟨nodes p hp,fun c hc => ih c (next p hp c hc)⟩

end Erdos1052.ForcedCore
