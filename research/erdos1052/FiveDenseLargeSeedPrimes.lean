import Mathlib.Data.Nat.Squarefree
import research.erdos1052.FiveDenseMillionSuppliers

/-! Large prime divisors of both seed factors in the dense support case. -/

namespace Erdos1052.DenseSmallSupport

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

private theorem dense_squarefree_support_dvd {x : ℕ} {Q : Finset ℕ}
    (squares : ∀ p, p.Prime → ¬p*p∣x)
    (support : ∀ p, p.Prime → p∣x → p∈Q) : x∣∏ p ∈ Q, p := by
  rw [← Nat.prod_primeFactors_of_squarefree (Nat.squarefree_iff_prime_squarefree.mpr squares)]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  exact support p prime div

private theorem dense_binary_seed_has_no_square_of_five {a : ℕ} (noFive : ¬5∣a) :
    ¬25∣2^a+1 := by
  have order : orderOf ((2:ZMod 25)^4)=5 := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    simpa using (orderOf_eq_prime_pow (p:=5) (n:=0) (x:=(2:ZMod 25)^4)
      (by decide +kernel) (by decide +kernel))
  rw [Nat.add_comm]
  exact dense_no_seed_odd_order order (by decide) (by decide) noFive

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem dense_large_seed_primes {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4)
    (seedTwo : ∀ p, p.Prime → p∣2^a+1 → p=5 ∨ p=41 ∨ p%12=1)
    (seedFive : ∀ p, p.Prime → p≠2 → p∣1+5^e → p%24=1)
    (noFive : ¬5∣a) (emin : 41≤e)
    (oldA : ∀ d∈({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a)
    (oldE : ∀ d∈({5,6,7,8,10,12,13,14,16,19,20,22,26,28,29,31,32,34,37,38}:Finset ℕ), e%(2*d)≠d) :
    ∃ b f, b∈P ∧ f∈P ∧ 1000000<b ∧ 1000000<f ∧ b∣2^a+1 ∧ f∣1+5^e ∧ b≠f := by
  obtain ⟨_,fromTwo,_,blockTwo,twoSquare,_,fromFive,blockFive⟩ := facts prime (hK5 e) balance
  have noMix {p : ℕ} (pp : p.Prime) (p2 : p≠2) (p5 : p≠5)
      (fromB : p∣2^a+1) (fromF : p∣1+5^e) : False :=
    S_sq prime (hK5 e) balance pp p2 (by simpa only [Finset.mem_singleton] using p5)
      ((mul_dvd_mul fromB fromF).mul_right _)
  have noExterior {q : ℕ} (mem : q∈P) (large : 623<q) (small : q≤1000000) :
      ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
    obtain ⟨p,hp,k,eq,_,_⟩ := dense_million_exterior_suppliers prime balance cutoff binary five
      seedTwo seedFive noFive oldA oldE q mem large small
    have q5 : q∉({5}:Finset ℕ) := by simp only [Finset.mem_singleton]; omega
    exact ⟨fun d => blockTwo q (prime q mem).1 (prime q mem).2 q5 d p hp ⟨k,eq⟩,
      fun d => blockFive q (prime q mem).1 (prime q mem).2 q5 d p hp ⟨k,eq⟩⟩
  have aMin := dense_binary_exponent_large prime balance cutoff binary five seedTwo oldA noFive emin
  have bOdd : ¬2∣2^a+1 := by
    intro d
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp d)
  have fNoFive : ¬5∣1+5^e := by
    intro d
    exact (by decide : ¬5∣1) ((Nat.dvd_add_left (dvd_pow_self 5 (by omega : e≠0))).mp d)
  have fHas313 : 313∣1+5^e :=
    (by decide : 313∣1+5^4).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=4) five)
  have bHasLarge : ∃ b∈P, 1000000<b ∧ b∣2^a+1 := by
    by_contra absent
    have d : 2^a+1∣∏ p∈({5,13,37,109}:Finset ℕ), p := by
      refine dense_squarefree_support_dvd ?_ ?_
      · intro p pp
        by_cases p2 : p=2
        · subst p
          exact fun h => bOdd ((dvd_mul_right 2 2).trans h)
        by_cases p5 : p=5
        · subst p
          exact dense_binary_seed_has_no_square_of_five noFive
        exact twoSquare p pp p2 (by simpa only [Finset.mem_singleton] using p5)
      · intro p pp h
        by_cases p5 : p=5
        · subst p
          decide
        have p2 : p≠2 := fun eq => bOdd (eq ▸ h)
        have mem := fromTwo p pp p2 (by simpa only [Finset.mem_singleton] using p5) h
        have upper : p≤1000000 := by
          by_contra! high
          exact absent ⟨p,mem,high,h⟩
        by_cases ext : 623<p
        · exact ((noExterior mem ext upper).1 h).elim
        have core := (cutoff p (by omega)).mp mem
        have not41 : p≠41 := fun eq => (by decide : 41∉denseCore) (eq ▸ core)
        have mod := ((seedTwo p pp h).resolve_left p5).resolve_left not41
        have not157 : p≠157 := by
          rintro rfl
          have mem313 := (cutoff 313 (by decide)).mpr (by decide)
          exact blockTwo 157 pp p2 (by decide) h 313 mem313 (by decide)
        have not313 : p≠313 := by
          rintro rfl
          exact noMix pp p2 p5 h fHas313
        exact (by decide : ∀ r∈denseCore, r%12=1 → r≠157 → r≠313 →
          r∈({5,13,37,109}:Finset ℕ)) p core mod not157 not313
    rw [show (∏ p∈({5,13,37,109}:Finset ℕ), p)=262145 by decide] at d
    have upper := Nat.le_of_dvd (by decide : 0<262145) d
    have lower := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 19≤a)
    norm_num at lower
    omega
  have fHasLarge : ∃ f∈P, 1000000<f ∧ f∣1+5^e := by
    by_contra absent
    have d : 1+5^e∣∏ p∈({2,313}:Finset ℕ), p := by
      refine dense_squarefree_support_dvd ?_ ?_
      · intro p pp h
        by_cases p2 : p=2
        · subst p
          have residue := (show (5:ℕ) ≡ 1 [MOD 4] by decide).pow e
          rw [one_pow] at residue
          change 5^e%4=1 at residue
          change 4∣1+5^e at h
          omega
        have p5 : p≠5 := by
          rintro rfl
          exact fNoFive ((dvd_mul_right 5 5).trans h)
        exact S_sq prime (hK5 e) balance pp p2 (by simpa only [Finset.mem_singleton] using p5)
          ((h.mul_left _).mul_right _)
      · intro p pp h
        by_cases p2 : p=2
        · subst p
          decide
        have p5 : p≠5 := fun eq => fNoFive (eq ▸ h)
        have mem := fromFive p pp p2 (by simpa only [Finset.mem_singleton] using p5) h
        have upper : p≤1000000 := by
          by_contra! high
          exact absent ⟨p,mem,high,h⟩
        by_cases ext : 623<p
        · exact ((noExterior mem ext upper).2 h).elim
        have core := (cutoff p (by omega)).mp mem
        have mod := seedFive p pp p2 h
        exact (by decide : ∀ r∈denseCore, r%24=1 → r∈({2,313}:Finset ℕ)) p core mod
    rw [show (∏ p∈({2,313}:Finset ℕ), p)=626 by decide] at d
    have upper := Nat.le_of_dvd (by decide : 0<626) d
    have lower := Nat.pow_le_pow_right (by decide : 0<5) (by omega : 5≤e)
    norm_num at lower
    omega
  obtain ⟨b,hb,bigB,bDiv⟩ := bHasLarge
  obtain ⟨f,hf,bigF,fDiv⟩ := fHasLarge
  exact ⟨b,f,hb,hf,bigB,bigF,bDiv,fDiv,fun eq =>
    noMix (prime b hb).1 (prime b hb).2 (by omega) bDiv (eq ▸ fDiv)⟩

end Erdos1052.DenseSmallSupport
