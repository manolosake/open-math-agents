import research.erdos1052.BudgetedCoreRemoval
import research.erdos1052.BudgetedResidualTail
import research.erdos1052.ForestCertificate

/-! The initial residual ledger for the six-factor branch with 43 and without 17 or 37. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

def fortyThreeCore : Finset ℕ := {5,7,11,13,19,23,31,43,137,547}

def fortyThreeFree : Finset ℕ := {13,19,31,43}

theorem forty_three_residual_ledger {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547)) :
    shifts (P\fortyThreeCore)∣2^a*(3^2*supportProd fortyThreeFree)*supportProd (P\fortyThreeCore) := by
  exact residual_ledger_of_known_core (B:=fortyThreeCore) (L:={5,7,11,23,137})
    (u:=4) (j:=22) sub (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide +kernel) ledger

private theorem forty_three_residual_lower {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (prime : ∀ p∈P, p.Prime) (low : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
    ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) ≤
      ∏ p∈P\fortyThreeCore, abundance p := by
  let R := P\fortyThreeCore
  have num : shifts R*412148815626240=shifts P := by
    have split : shifts R*shifts fortyThreeCore=shifts P := Finset.prod_sdiff (f:=fun p=>1+p) sub
    exact (show shifts fortyThreeCore=412148815626240 by decide +kernel) ▸ split
  have den : supportProd R*218485973801095=supportProd P := by
    have split : supportProd R*supportProd fortyThreeCore=supportProd P := Finset.prod_sdiff (f:=fun p=>p) sub
    exact (show supportProd fortyThreeCore=218485973801095 by decide +kernel) ▸ split
  rw [←num,←den] at low
  have qlow : (2:ℚ)^256*4374*((supportProd R:ℚ)*218485973801095) ≤
      ((2:ℚ)^256+1)*2188*((shifts R:ℚ)*412148815626240) := by exact_mod_cast low
  have pos (p : ℕ) (hp : p∈R) : 0<p := (prime p (Finset.mem_sdiff.mp hp).1).pos
  rw [←abundance_times_support pos] at qlow
  have positive : 0<(supportProd R:ℚ) := by
    exact_mod_cast (Finset.prod_pos pos : 0<supportProd R)
  have low' : ((2:ℚ)^256*4374*218485973801095)*(supportProd R:ℚ) ≤
      ((∏ p∈R, abundance p)*(((2:ℚ)^256+1)*2188*412148815626240))*(supportProd R:ℚ) := by
    convert qlow using 1 <;> ring
  exact (div_le_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right low' positive)

private theorem odd_part_divides_free {a C p : ℕ} {R : Finset ℕ}
    (prime : ∀ r∈R, r.Prime ∧ r≠2) (mem : p∈R) (least : ∀ r∈R, p≤r)
    (ledger : shifts R ∣ 2^a*C*supportProd R) : ordCompl[2] (p+1) ∣ C := by
  have cop : Nat.Coprime (p+1) (supportProd R) := Nat.Coprime.prod_right fun r hr => by
    have no : ¬r∣p+1 := by
      intro div
      have h := two_mul_le (prime r hr).1 (prime r hr).2 (prime p mem).1 (prime p mem).2 div
      have le := least r hr
      have lo := (prime p mem).1.two_le
      omega
    exact ((prime r hr).1.coprime_iff_not_dvd.mpr no).symm
  have pShift : p+1∣shifts R := by
    simpa only [shifts,Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun r => r+1) mem
  have into : p+1∣2^a*C := cop.dvd_of_dvd_mul_right (pShift.trans ledger)
  have notTwo := Nat.not_dvd_ordCompl Nat.prime_two (show p+1≠0 by omega)
  have clean := (Nat.prime_two.coprime_iff_not_dvd.mpr notTwo).symm.pow_right a
  exact clean.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd (p+1) 2).trans into)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem forty_three_least_residual {a : ℕ} {P : Finset ℕ} (sub : fortyThreeCore⊆P)
    (prime : ∀ p∈P, p.Prime ∧ 3<p) (no17 : 17∉P) (no37 : 37∉P)
    (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547))
    (low : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
    let R := P\fortyThreeCore
    ∃ p∈R, (∀ r∈R, p≤r) ∧ p∈({47,61,71,103,113,127,151,191}:Finset ℕ) := by
  let R := P\fortyThreeCore
  have rPrime (p : ℕ) (hp : p∈R) : p.Prime ∧ p≠2 := by
    have v := prime p (Finset.mem_sdiff.mp hp).1
    exact ⟨v.1, by have := v.2; omega⟩
  have hLedger := forty_three_residual_ledger sub ledger
  have lower := forty_three_residual_lower sub (fun p hp => (prime p hp).1) low
  have existsSmall : ∃ p∈R, p<209 := by
    by_contra! absent
    have bound := budgeted_residual_tail (m:=209) (by decide) (F:=fortyThreeFree)
      (by decide +kernel) rPrime absent hLedger
    have gap : (terminalFactor 209)^((fortyThreeFree.card)+2)*(2048/2047) <
        ((2:ℚ)^256*4374*218485973801095)/(((2:ℚ)^256+1)*2188*412148815626240) := by
      decide +kernel
    exact (not_lt_of_ge lower) (bound.trans_lt gap)
  obtain ⟨q,hq,qsmall⟩ := existsSmall
  have nonempty : R.Nonempty := ⟨q,hq⟩
  let p := R.min' nonempty
  have mem := Finset.min'_mem R nonempty
  have least (r : ℕ) (hr : r∈R) : p≤r := Finset.min'_le R r hr
  have small : p<209 := (least q hq).trans_lt qsmall
  have d := odd_part_divides_free rPrime mem least hLedger
  have table : ∀ i : Fin 209, i.val.Prime → 3 < i.val → i.val∉fortyThreeCore → i.val≠17 → i.val≠37 →
      ordCompl[2] (i.val+1) ∣ 3^2*supportProd fortyThreeFree →
      i.val∈({47,61,71,103,113,127,151,191}:Finset ℕ) := by decide +kernel
  have pP := (Finset.mem_sdiff.mp mem).1
  exact ⟨p,mem,least,table ⟨p,small⟩ (rPrime p mem).1 (prime p pP).2
    (Finset.mem_sdiff.mp mem).2 (fun h => no17 (h ▸ pP)) (fun h => no37 (h ▸ pP)) d⟩

theorem forty_three_next_ledger {a p : ℕ} {R : Finset ℕ} (pr : ∀ r∈R, r.Prime ∧ r≠2)
    (mem : p∈R) (least : ∀ r∈R, p≤r)
    (ledger : shifts R∣2^a*2963259*supportProd R) :
    shifts (R.erase p)∣2^a*((2963259/(ordCompl[2] (p+1)))*p)*supportProd (R.erase p) := by
  have div := odd_part_divides_free pr mem least ledger
  have pos : 0<ordCompl[2] (p+1) := Nat.pos_of_dvd_of_pos div (by decide)
  apply residual_ledger_after_first (u:=(p+1).factorization 2) mem pos _ div ledger
  exact (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm

end Erdos1052.ForcedCore
