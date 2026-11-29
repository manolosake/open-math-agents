import research.erdos1052.FiveDenseCompletePrefix

/-! Enumeration of the exterior support up to one million. -/

namespace Erdos1052.DenseSmallSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

def denseFarExterior : Finset ℕ := {81853,81919,102259,102397,127849,131071,159871,163819,199831,199999,204517,204793,255649,255847,262111,319819,319831,327619,409033,409579,511297,511579,511591,511711,524221,524287,639487,639637,639679,639949,655351,799999,818239,819157,999199,999499,999979}

def denseMillionExterior : Finset ℕ := denseNamedExterior ∪ denseFarExterior

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem dense_root_million_prefix {p i j : ℕ} (prime : p.Prime)
    (small : p≤1000000) (large : 623<p) (shape : p+1=2^i*5^j) :
    p∈denseMillionExterior := by
  have iBound : i<20 := by
    by_contra! h
    have floor := Nat.pow_le_pow_right (by decide : 0<2) h
    have dvd : 2^i∣p+1 := shape ▸ dvd_mul_right _ _
    have roof := Nat.le_of_dvd (by omega : 0<p+1) dvd
    change 1048576≤2^i at floor
    omega
  have jBound : j<9 := by
    by_contra! h
    have floor := Nat.pow_le_pow_right (by decide : 0<5) h
    have dvd : 5^j∣p+1 := shape ▸ dvd_mul_left _ _
    have roof := Nat.le_of_dvd (by omega : 0<p+1) dvd
    change 1953125≤5^j at floor
    omega
  have data : ∀ i : Fin 20, ∀ j : Fin 9,
      let x := 2^i.val*5^j.val-1
      623<x → x≤1000000 → x∈denseMillionExterior ∨
        ∃ d∈({2,3,7,11,17,19,23,29,31,79,191}:Finset ℕ), 1<d ∧ d<x ∧ d∣x := by
    decide +kernel
  have eq : 2^i*5^j-1=p := by omega
  rcases data ⟨i,iBound⟩ ⟨j,jBound⟩ (eq ▸ large) (eq ▸ small) with member|⟨d,_,lo,hi,div⟩
  · change 2^i*5^j-1∈denseMillionExterior at member
    exact eq ▸ member
  · change d<2^i*5^j-1 at hi
    change d∣2^i*5^j-1 at div
    rw [eq] at hi div
    rcases (Nat.dvd_prime prime).mp div with first|last <;> omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem dense_child_million_prefix {p q k : ℕ} (prime : p.Prime)
    (small : p≤1000000) (large : 623<p) (shape : p+1=q*k)
    (parent : q∈denseMillionExterior)
    (kMem : k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ)) : p∈denseMillionExterior := by
  have data : ∀ q∈denseMillionExterior, ∀ k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ),
      let x := q*k-1
      623<x → x≤1000000 → x∈denseMillionExterior ∨
        ∃ d∈({5,7,11,13,17,19,23,29,31,37,43,47,53,61,67,79,97,101,127,163,167,173,181,193,197,241,277,337,347,449,541}:Finset ℕ), 1<d ∧ d<x ∧ d∣x := by
    decide +kernel
  have eq : q*k-1=p := by omega
  rcases data q parent k kMem (eq ▸ large) (eq ▸ small) with member|⟨d,_,lo,hi,div⟩
  · change q*k-1∈denseMillionExterior at member
    exact eq ▸ member
  · change d<q*k-1 at hi
    change d∣q*k-1 at div
    rw [eq] at hi div
    rcases (Nat.dvd_prime prime).mp div with first|last <;> omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem dense_exterior_million_prefix {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (cutoff : ∀ p≤623, p∈P ↔ p∈denseCore) (binary : a%36=18) (five : e%8=4) :
    ∀ p∈P, 623<p → p≤1000000 → p∈denseMillionExterior := by
  obtain ⟨close,_,_,_,_,_,_,_⟩ := facts prime (hK5 e) balance
  have has11 := (cutoff 11 (by decide)).mpr (by decide)
  have coreBound : ∀ r∈denseCore, r≤623 := by decide
  have namedBound : ∀ r∈denseMillionExterior, 1249≤r := by decide
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp large small
    have outside : p∉denseCore := fun h => by
      have b := coreBound p h
      omega
    have pp := (prime p hp).1
    by_cases oddDivisor : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠5 ∧ q∣p+1
    · obtain ⟨q,qp,q2,q5,dvd⟩ := oddDivisor
      have qLarge : 623<q := by
        by_contra! low
        exact (dense_exterior_has_no_small_odd_factor prime balance cutoff binary five hp outside qp q2 q5 low) dvd
      have qMem := close q qp q2 (by simpa only [Finset.mem_singleton] using q5) p hp dvd
      obtain ⟨k,shape⟩ := dvd
      have oddP := Nat.odd_iff.mp (pp.odd_of_ne_two (prime p hp).2)
      have oddQ := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
      have kEven : k%2=0 := by
        have mod := congrArg (fun x : ℕ => x%2) shape
        change (p+1)%2=(q*k)%2 at mod
        rw [Nat.mul_mod q k 2,oddQ] at mod
        omega
      have positive : 0<k := by
        by_contra! z
        have hz : k=0 := by omega
        simp [hz] at shape
      have qLt : q<p := by
        have b := Nat.mul_le_mul_left q (by omega : 2≤k)
        omega
      have qKnown := ih q qLt qMem qLarge (by omega)
      have kBound : k≤800 := by
        have b := Nat.mul_le_mul_right k (namedBound q qKnown)
        omega
      have kOddFactors : ∀ c : ℕ, c.Prime → c≠2 → c∣k → c=5 := by
        intro c cp c2 cd
        by_contra c5
        have cRoof := Nat.le_of_dvd positive cd
        have cDiv : c∣p+1 := shape ▸ dvd_mul_of_dvd_right cd q
        by_cases cSmall : c≤623
        · exact (dense_exterior_has_no_small_odd_factor prime balance cutoff binary five hp outside cp c2 c5
            cSmall) cDiv
        · have cMem := close c cp c2 (by simpa only [Finset.mem_singleton] using c5) p hp cDiv
          have cKnown := dense_exterior_prefix prime balance cutoff binary five c cMem (by omega) (by omega)
          have floor := (by decide : ∀ w∈denseNamedExterior, 1249≤w) c cKnown
          omega
      have qSix := dense_large_mod_six prime balance has11 qMem qLarge
      have pSix := dense_large_mod_six prime balance has11 hp large
      have mod := congrArg (fun x : ℕ => x%6) shape
      change (p+1)%6=(q*k)%6 at mod
      rw [Nat.mul_mod q k 6,qSix] at mod
      have kMod : k%6=2 := by omega
      have finite := dense_small_cofactor kMod (by omega) kOddFactors
      have short : k∈({2,8,20,32,50,80,128,200,320,500,512,800}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at finite ⊢
        omega
      exact dense_child_million_prefix pp small large shape qKnown short
    · have factor (c : ℕ) (cp : c.Prime) (c2 : c≠2) (dvd : c∣p+1) : c=5 := by
        by_contra c5
        exact oddDivisor ⟨c,cp,c2,c5,dvd⟩
      obtain ⟨i,j,shape⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : p+1≠0) factor
      exact dense_root_million_prefix pp small large shape

end Erdos1052.DenseSmallSupport
