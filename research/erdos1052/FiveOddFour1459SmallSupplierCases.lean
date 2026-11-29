import research.erdos1052.FiveOddFourDeepChainCertificate
import research.erdos1052.FiveOddFourHigh2539RequiredPrimes

/-! In the 1459 branch, at least one of the five smaller suppliers is necessary. -/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_odd_four_997_has_small_supplier_from_1459 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p) :
    2917∈P ∨ 5113∈P ∨ 5077∈P ∨ 16381∈P ∨ 19477∈P := by
  by_contra missing
  push Not at missing
  obtain ⟨no2917,no5113,no5077,no16381,no19477⟩ := missing
  have fourDvd : 4∣e := ⟨e/4,by omega⟩
  obtain ⟨r,hr,dr,cases1459⟩ := five_odd_four_1459_supplier_cases prime balance a3 fourDvd no2mod3 core p1459
  have source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p :=
    ⟨r,hr,dr,cases1459.resolve_left (fun eq => no2917 (eq ▸ hr))⟩
  obtain ⟨_,_,t,ht,dt,cases2557⟩ := five_odd_four_2557_support_with_large_1459_supplier prime balance odd
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
  have source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p :=
    ⟨t,ht,dt,cases2557.resolve_left (fun eq => no5113 (eq ▸ ht))⟩
  obtain ⟨_,_,u,hu,du,cases2539⟩ := five_odd_four_2539_support_with_large_2557_supplier prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557
  have source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p :=
    ⟨u,hu,du,cases2539.resolve_left (fun eq => no5077 (eq ▸ hu))⟩
  have required := five_odd_four_high2539_required_primes prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539
  have p8191 : 8191∈P := required (by decide)
  obtain ⟨v,hv,dv,cases8191⟩ := five_odd_four_8191_supplier_cases prime balance no2mod3 core fourDvd p8191
  have source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p :=
    ⟨v,hv,dv,cases8191.resolve_left (fun eq => no16381 (eq ▸ hv))⟩
  obtain ⟨_,_,w,hw,dw,cases9739⟩ := five_odd_four_9739_support_with_large_8191_supplier prime balance odd a3
    no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
  have source9739 : ∃ p∈P,9739∣p+1 ∧ 486949≤p :=
    ⟨w,hw,dw,cases9739.resolve_left (fun eq => no19477 (eq ▸ hw))⟩
  exact five_odd_four_997_excludes_large_supplier_chain_from_1459 prime balance odd no2mod3 minimum emin
    four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191 source9739

theorem five_odd_four_9739_supplied_by_19477_after_large_8191 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p) : 19477∈P ∧ ∀ r∈P, 9739∣r+1 → r=19477 := by
  obtain ⟨p9739,_,w,hw,dw,cases⟩ := five_odd_four_9739_support_with_large_8191_supplier
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191
  have eq : w=19477 := by
    rcases cases with small|large
    · exact small
    · exact (five_odd_four_997_excludes_large_supplier_chain_from_1459 prime balance odd no2mod3 minimum emin
        four core no313 p997 p1459 source127 source997 source1459 source2557 source2539 source8191
        ⟨w,hw,dw,large⟩).elim
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  refine ⟨eq ▸ hw,?_⟩
  intro r hr div
  exact (unique 9739 (prime _ p9739).1 (by decide) (by decide) r hr w hw div dw).trans eq

end Erdos1052.ForcedCore
