import research.erdos1052.PrimeWindow
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! A uniform abundancy bound for a large residual support with a finite odd-prime budget. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)

theorem budgeted_residual_tail {m a b : ℕ} {F T : Finset ℕ} (large : 128 ≤ m)
    (freePrime : ∀ r∈F, r.Prime) (prime : ∀ p∈T, p.Prime ∧ p≠2)
    (floor : ∀ p∈T, m≤p) (ledger : shifts T ∣ 2^a*(3^b*supportProd F)*supportProd T) :
    (∏ p∈T, abundance p) ≤ (terminalFactor m)^(F.card+b)*(2048/2047) := by
  classical
  let w (r : ℕ) := if r=2 then 1 else if r < m then terminalFactor m else potential r
  have mOne : 1 ≤ terminalFactor m := by
    have m' : (128:ℚ) ≤ m := by exact_mod_cast large
    unfold terminalFactor
    exact (one_le_div (by linarith)).mpr (by linarith)
  have one (r : ℕ) : 1 ≤ w r := by
    unfold w
    split_ifs
    · rfl
    · exact mOne
    · exact potential_ge_one r
  have potBound {r : ℕ} (hr : m≤r) : potential r ≤ terminalFactor m := by
    have lower : (128:ℚ) ≤ r := by exact_mod_cast (large.trans hr)
    have r2 : 2<r := by omega
    have toTerminal : potential r ≤ terminalFactor r := by
      simp only [potential, if_pos r2, terminalFactor]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact toTerminal.trans (B_anti (by omega) hr)
  have bound (r : ℕ) : w r ≤ terminalFactor m := by
    unfold w
    split_ifs with eq small
    · exact mOne
    · rfl
    · exact potBound (by omega)
  have wp2 : w 2=1 := by simp [w]
  have wpot (p : ℕ) (hp : p∈T) : w p=potential p := by
    simp [w,(prime p hp).2, Nat.not_lt.mpr (floor p hp)]
  have nonterminal (p : ℕ) (hp : p∈T) (hn : ¬∃ k : ℕ, 1+p=2^k) :
      abundance p*w p ≤ primeWeightProduct w (1+p) := by
    obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
    have p2 : 2<p := by have := floor p hp; omega
    have term : terminalFactor p ≤ w r := by
      by_cases small : r < m
      · simp only [w,if_neg r2,if_pos small]
        exact B_anti (by omega) (floor p hp)
      · simp only [w,if_neg r2,if_neg small]
        rw [←charge_eq p2]
        apply charge_le_at_floor p2 (by have := rp.two_le; omega)
        exact child_size (prime p hp).1 (prime p hp).2 rp r2 div
    rw [wpot p hp,charge_eq p2]
    exact term.trans ((primeWeightProduct.prime w rp).symm.le.trans
      (primeWeightProduct.mono_dvd w one (by omega) div))
  have fpos : supportProd F ≠ 0 := (Finset.prod_pos fun p hp => (freePrime p hp).pos).ne'
  have budget : primeWeightProduct w (3^b*supportProd F) ≤ (terminalFactor m)^(F.card+b) := by
    rw [primeWeightProduct.mul w (by positivity) fpos]
    rw [show primeWeightProduct w (3^b) = (w 3)^b by
      simp [primeWeightProduct,Nat.prime_three.primeFactorsList_pow]]
    have support : primeWeightProduct w (supportProd F) ≤ (terminalFactor m)^F.card := by
      rw [supportProd,primeWeightProduct.prod w F (fun p => p) (fun p hp => (freePrime p hp).pos)]
      rw [←Finset.prod_const]
      exact Finset.prod_le_prod (fun p _ => zero_le_one.trans (primeWeightProduct.ge_one w one p))
        (fun p hp => (primeWeightProduct.prime w (freePrime p hp)).trans_le (bound p))
    rw [pow_add,mul_comm ((terminalFactor m)^F.card)]
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one 3)) (bound 3) _)
      support (zero_le_one.trans (primeWeightProduct.ge_one w one _))
      (pow_nonneg (zero_le_one.trans mOne) _)
  have body := weighted_residual_majorant w one wp2 (mul_ne_zero (by positivity) fpos)
    prime ledger nonterminal
  let β (p : ℕ) := if m≤p then terminalFactor p else 1
  have beta_eq (p : ℕ) (hp : p∈terminalSet T) :
      abundance p*w p=β p := by
    have pT := (mem_terminalSet.mp hp).1
    rw [wpot p pT,charge_eq (by have := floor p pT; omega)]
    simp [β,floor p pT]
  have tail : (∏ p∈terminalSet T, (abundance p*w p)) ≤ 2048/2047 := by
    rw [Finset.prod_congr rfl beta_eq]
    have small (p : ℕ) (hp : p≤127) : β p=1 := by
      simp [β,show ¬ m ≤ p by omega]
    have c := mersenne_bound β (terminalSet T)
      (fun p hp => (prime p (mem_terminalSet.mp hp).1).1)
      (fun p hp => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hp).2)
      (fun p hp => by
        have leP := floor p (mem_terminalSet.mp hp).1
        have h' : (128:ℚ) ≤ p := by exact_mod_cast (large.trans leP)
        simp only [β, if_pos leP,terminalFactor]
        exact ⟨div_pos (by linarith) (by linarith),le_rfl⟩)
      (by simp [small 3 (by decide),small 7 (by decide),small 31 (by decide),small 127 (by decide)])
    simpa [small 3 (by decide),small 7 (by decide),small 31 (by decide),small 127 (by decide)] using c
  apply body.trans
  exact mul_le_mul budget tail
    (Finset.prod_nonneg fun p hp => mul_nonneg (by unfold abundance; positivity)
      (zero_le_one.trans (one p))) (pow_nonneg (zero_le_one.trans mOne) _)

end Erdos1052.ForcedCore
