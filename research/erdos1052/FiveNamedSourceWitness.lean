import research.erdos1052.FiveTerminalSourceChoices

/-!
# A forced pair of support primes for each surviving source

The exceptional values are classified by the three checked profiles.
The parent of each such value obeys a gap, with a stronger bound and
an additional forced support prime when the source is 59.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

theorem five_named_source_witness {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5 ∉ P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (a_min : 20≤a) (e_min : 41≤e) (even_a : Even a) (terminal : e%4=2) :
    ∃ q ∈ P, ∃ p ∈ P, ∃ k : ℕ, 3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ P ∧ 8731≤p)) := by
  obtain ⟨q,hq,div,named⟩ := five_terminal_source_choices prime five_absent balance a_min e_min terminal
  have hK (r : ℕ) (pr : r.Prime) (d : r ∣ 5^e) : r ∈ ({5} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_five).mp (pr.dvd_of_dvd_pow d))
  have unique := (facts prime hK balance).2.2.1
  have only (r : ℕ) (hr : r ∈ P) (supply : 3 ∣ r+1) : r=q :=
    unique 3 (by decide) (by decide) (by decide) r hr q hq supply div
  by_cases h : q=59
  · subst q
    have present := five_terminal_supplier59_requires37 prime balance a_min e_min terminal only
    obtain ⟨p,hp,k,eq,cong,lo⟩ := five_terminal_supplier59_large_parent
      prime balance a_min e_min even_a terminal hq only
    exact ⟨59,hq,p,hp,k,div,eq,cong,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,present,lo⟩)))⟩
  · have even_e : Even e := Nat.even_iff.mpr (by omega)
    obtain ⟨p,hp,k,eq,cong,choice⟩ := five_named_supplier_gaps prime balance even_a even_e hq named only
    refine ⟨q,hq,p,hp,k,div,eq,cong,?_⟩
    exact choice.imp_right (fun v => v.imp_right (fun w => w.imp_right
      (fun x => x.imp_right (fun y => (h y.1).elim))))

theorem five_unitary_named_source_witness {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (a_min : 20 ≤ padicValNat 2 n) (e_min : 41 ≤ n.factorization 5)
    (even_a : Even (padicValNat 2 n)) (terminal : n.factorization 5 % 4 = 2) :
    ∃ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, ∃ k : ℕ,
      3 ∣ q+1 ∧ p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ 37 ∈ n.primeFactors ∧ 8731≤p)) := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ))
  have nz := perfect.2.ne'
  have five_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_five,(dvd_pow_self 5 two_ne_zero).trans ((repeated 5).mpr rfl).2.2,nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (p5 : p ≠ 5) :
      n.factorization p = 1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    by_contra h
    exact p5 ((repeated p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩)
  obtain ⟨prime,balance⟩ := kernel_balance_one perfect five_mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have sub {p : ℕ} (h : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have five_absent : 5 ∉ P := by simp [P]
  obtain ⟨q,hq,p,hp,k,div,eq,cong,choices⟩ := five_named_source_witness prime five_absent
    balance a_min e_min even_a terminal
  refine ⟨q,sub hq,p,sub hp,k,div,eq,cong,?_⟩
  exact choices.imp_right (fun v => v.imp_right (fun w => w.imp_right
    (fun x => x.imp_right (fun y => ⟨y.1,sub y.2.1,y.2.2⟩))))

end Erdos1052.ForcedCore
