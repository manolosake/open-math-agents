import research.erdos1052.BudgetedResidualTail

/-! The unused odd factors of a residual support can be charged individually. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti mersenne_bound)

def cappedPotential (m r : ℕ) : ℚ := min (potential r) (terminalFactor m)

def availableTerminalFactor (m : ℕ) (A : Finset ℕ) (r : ℕ) : ℚ :=
  if m ≤ r ∧ r∉A then terminalFactor r else 1

theorem individual_residual_weights {m a b : ℕ} {F T A : Finset ℕ} (m4 : 4 ≤ m)
    (freePrime : ∀ r∈F, r.Prime) (prime : ∀ p∈T, p.Prime ∧ p≠2)
    (floor : ∀ p∈T, m≤p) (absent : Disjoint T A)
    (ledger : shifts T ∣ 2^a*(3^b*supportProd F)*supportProd T) :
    (∏ p∈T, abundance p) ≤
      (cappedPotential m 3)^b*(∏ r∈F, cappedPotential m r)*
        (availableTerminalFactor m A 3 * availableTerminalFactor m A 7 *
         availableTerminalFactor m A 31 * availableTerminalFactor m A 127 * (2048/2047)) := by
  classical
  let w := cappedPotential m
  let β := availableTerminalFactor m A
  have mOne : 1 ≤ terminalFactor m := by
    have mq : (4:ℚ) ≤ m := by exact_mod_cast m4
    unfold terminalFactor
    exact (one_le_div (by linarith)).mpr (by linarith)
  have one (r : ℕ) : 1 ≤ w r := le_min (potential_ge_one r) mOne
  have wp2 : w 2=1 := by simp [w,cappedPotential,potential,min_eq_left mOne]
  have wpot {p : ℕ} (hp : p∈T) : w p=potential p := by
    have h := floor p hp
    have lo : 2<p := by omega
    have rq : (4:ℚ) ≤ p := by exact_mod_cast (m4.trans h)
    have bound : potential p ≤ terminalFactor p := by
      simp only [potential,if_pos lo,terminalFactor]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact min_eq_left (bound.trans (B_anti (by omega) h))
  have nonterminal (p : ℕ) (hp : p∈T) (hn : ¬∃ k : ℕ, 1+p=2^k) :
      abundance p*w p ≤ primeWeightProduct w (1+p) := by
    obtain ⟨r,rp,r2,div⟩ := odd_factor_of_shift hn
    have pp := prime p hp
    have p2 : 2<p := by have := floor p hp; omega
    rw [wpot hp,charge_eq p2]
    have charge : terminalFactor p ≤ potential r := by
      rw [←charge_eq p2]
      exact charge_le_at_floor p2 (by have := rp.two_le; omega) (child_size pp.1 pp.2 rp r2 div)
    have le : terminalFactor p ≤ w r := le_min charge (B_anti (by omega) (floor p hp))
    exact le.trans ((primeWeightProduct.prime w rp).symm.le.trans
      (primeWeightProduct.mono_dvd w one (by omega) div))
  have fpos : supportProd F ≠ 0 := (Finset.prod_pos fun p hp => (freePrime p hp).pos).ne'
  have budget : primeWeightProduct w (3^b*supportProd F) = (w 3)^b*(∏ r∈F,w r) := by
    rw [primeWeightProduct.mul w (by positivity) fpos]
    rw [show primeWeightProduct w (3^b) = (w 3)^b by
      simp [primeWeightProduct,Nat.prime_three.primeFactorsList_pow]]
    congr 1
    unfold supportProd
    rw [primeWeightProduct.prod w F (fun p => p) (fun p hp => (freePrime p hp).pos)]
    exact Finset.prod_congr rfl (fun r hr => primeWeightProduct.prime w (freePrime r hr))
  have body := weighted_residual_majorant w one wp2 (mul_ne_zero (by positivity) fpos)
    prime ledger nonterminal
  have beta_eq (p : ℕ) (hp : p∈terminalSet T) : abundance p*w p=β p := by
    have mem := (mem_terminalSet.mp hp).1
    have ge := floor p mem
    have yes : m ≤ p ∧ p∉A := ⟨ge,fun h => Finset.disjoint_left.mp absent mem h⟩
    rw [wpot mem,charge_eq (by omega : 2<p)]
    exact (if_pos yes).symm
  have aboveOne (p : ℕ) : 1 ≤ β p := by
    unfold β availableTerminalFactor
    split_ifs with yes
    · have pq : (4:ℚ) ≤ p := by exact_mod_cast (m4.trans yes.1)
      unfold terminalFactor
      exact (one_le_div (by linarith)).mpr (by linarith)
    · rfl
  have tail := mersenne_bound β (terminalSet T)
    (fun p hp => (prime p (mem_terminalSet.mp hp).1).1)
    (fun p hp => by simpa only [Nat.add_comm] using (mem_terminalSet.mp hp).2)
    (fun p hp => by
      have mem := (mem_terminalSet.mp hp).1
      have h : m≤p ∧ p∉A := ⟨floor p mem,fun ha => Finset.disjoint_left.mp absent mem ha⟩
      simp only [β,availableTerminalFactor,if_pos h]
      exact ⟨zero_lt_one.trans_le (by simpa [β,availableTerminalFactor,h] using aboveOne p),le_rfl⟩)
    ⟨aboveOne 3,aboveOne 7,aboveOne 31,aboveOne 127⟩
  rw [budget,Finset.prod_congr rfl beta_eq] at body
  exact body.trans (mul_le_mul_of_nonneg_left tail
    (mul_nonneg (pow_nonneg (zero_le_one.trans (one 3)) _)
      (Finset.prod_nonneg fun r _ => zero_le_one.trans (one r))))

end Erdos1052.ForcedCore
