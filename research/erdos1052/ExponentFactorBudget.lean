import research.erdos1052.MultiplicativeForest

/-!
# Odd prime multiplicities and Mersenne members of a completion

Counting odd prime factors with multiplicity in the unitary-perfect
identity gives an explicit inequality at one exponent. Every shifted
non-Mersenne support prime accounts for at least one odd factor.
Factoring the exponent into odd prime steps gives a lower bound on the
number of factors of 2^a+1, since each odd multiplication of the exponent
makes the previous seed a proper divisor of the next. The squarefree odd
part case was classified by Graham (1989). @Progren established the exact
odd-factor conservation law (omega_conservation), building on @witeg4
and @ubuwaits. We count odd factors directly for normalized completions
and use the exponent divisibility chain to obtain an explicit bound.
-/

namespace Erdos1052.ForcedCore

def oddFactorCount (n : ℕ) : ℕ := (n.primeFactorsList.filter (· != 2)).length

theorem oddFactorCount_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddFactorCount (x*y) = oddFactorCount x+oddFactorCount y := by
  simpa only [oddFactorCount,List.filter_append,List.length_append] using
    ((Nat.perm_primeFactorsList_mul hx hy).filter (· != 2)).length_eq

theorem oddFactorCount_prime {p : ℕ} (pr : p.Prime) (odd : p ≠ 2) : oddFactorCount p = 1 := by
  simp [oddFactorCount,Nat.primeFactorsList_prime pr,odd]

theorem oddFactorCount_two_pow (a : ℕ) : oddFactorCount (2^a)=0 := by
  induction a with
  | zero => simp [oddFactorCount]
  | succ a ih =>
    rw [pow_succ,oddFactorCount_mul (by positivity) (by decide),ih]
    simp [oddFactorCount,Nat.primeFactorsList_prime Nat.prime_two]

theorem oddFactorCount_pos_iff {n : ℕ} (hn : n ≠ 0) :
    0 < oddFactorCount n ↔ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  rw [oddFactorCount,List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hm,ho⟩ := List.mem_filter.mp hp
    obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hn).mp hm
    exact ⟨p,pr,by simpa using ho,hd⟩
  · rintro ⟨p,pr,ho,hd⟩
    exact ⟨p,List.mem_filter.mpr ⟨(Nat.mem_primeFactorsList hn).mpr ⟨pr,hd⟩,by simpa using ho⟩⟩

theorem oddFactorCount_prod {ι : Type*} (D : Finset ι) (f : ι → ℕ)
    (pos : ∀ i ∈ D, 0 < f i) :
    oddFactorCount (∏ i ∈ D, f i) = ∑ i ∈ D, oddFactorCount (f i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [oddFactorCount]
  | @insert i D hi ih =>
    have hD : ∀ j ∈ D, 0<f j := fun j hj => pos j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,oddFactorCount_mul (pos i (Finset.mem_insert_self ..)).ne'
      (Finset.prod_pos hD).ne',ih hD]

theorem completion_odd_factor_identity {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ho : ∀ q ∈ S, q ≠ 2) :
    oddFactorCount (2^a+1) + oddFactorCount (sigma c) + (∑ q ∈ S, oddFactorCount (1+q)) =
      oddFactorCount c + S.card := by
  have ss : 0 < shifts S := Finset.prod_pos fun q _ => by omega
  have sp : 0 < supportProd S := Finset.prod_pos fun q hq => (H.primes q hq).1.pos
  have sc : 0 < sigma c := Finset.prod_pos fun q _ => by omega
  have hc := H.core_pos
  have iden := congrArg oddFactorCount H.balance
  rw [oddFactorCount_mul (by positivity) ss.ne',oddFactorCount_mul (by positivity) sc.ne',
    oddFactorCount_mul (by positivity) sp.ne',oddFactorCount_mul (by decide) (by positivity),
    oddFactorCount_mul (by positivity) hc.ne',oddFactorCount_two_pow] at iden
  have tw : oddFactorCount 2 = 0 := by simp [oddFactorCount,Nat.primeFactorsList_prime Nat.prime_two]
  have shiftsCount := oddFactorCount_prod S (fun q => 1+q) (fun q _ => by omega)
  have supportCount := oddFactorCount_prod S id (fun q hq => (H.primes q hq).1.pos)
  have sumCount : (∑ q ∈ S, oddFactorCount q)=S.card := by
    calc
      _ = ∑ _q ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun q hq => oddFactorCount_prime (H.primes q hq).1 (ho q hq)
      _ = _ := by simp
  change oddFactorCount (shifts S) = _ at shiftsCount
  change oddFactorCount (supportProd S) = ∑ q ∈ S, oddFactorCount q at supportCount
  simpa only [tw,Nat.zero_add,shiftsCount,supportCount,sumCount] using iden

theorem exponent_seed_factor_budget {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ho : ∀ q ∈ S, q ≠ 2) :
    oddFactorCount (2^a+1)+oddFactorCount (sigma c) ≤ oddFactorCount c+(terminalSet S).card := by
  classical
  have sub : terminalSet S ⊆ S := fun _ h => (mem_terminalSet.mp h).1
  have card := Finset.card_sdiff_add_card_eq_card sub
  have lower : (S \ terminalSet S).card ≤ ∑ q ∈ S, oddFactorCount (1+q) := calc
    _ = ∑ _q ∈ S \ terminalSet S, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ S \ terminalSet S, oddFactorCount (1+q) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hm,out⟩ := Finset.mem_sdiff.mp hq
      have notPow : ¬∃ k : ℕ, 1+q=2^k := fun h => out (mem_terminalSet.mpr ⟨hm,h⟩)
      obtain ⟨p,pr,odd,hd⟩ := odd_factor_of_shift notPow
      exact (oddFactorCount_pos_iff (by omega)).mpr ⟨p,pr,odd,hd⟩
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have sum := completion_odd_factor_identity H ho
  omega

theorem exponent_seed_odd {a : ℕ} (ha : 0<a) : Odd (2^a+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact ⟨2^k,by rw [pow_succ]; omega⟩

theorem oddFactorCount_pos_of_odd {n : ℕ} (hn : 1<n) (odd : Odd n) : 0 < oddFactorCount n := by
  obtain ⟨p,pr,hd⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
  exact (oddFactorCount_pos_iff (by omega)).mpr ⟨p,pr,odd.ne_two_of_dvd_nat hd,hd⟩

private theorem odd_factor_count_grows {x y : ℕ} (hx : 0<x) (lt : x<y) (odd : Odd y)
    (dvd : x ∣ y) : oddFactorCount x < oddFactorCount y := by
  obtain ⟨k,rfl⟩ := dvd
  have hk : 1 < k := by
    by_contra! h
    have upper := Nat.mul_le_mul_left x h
    rw [mul_one] at upper
    omega
  have hk' := oddFactorCount_pos_of_odd hk (odd.of_dvd_nat (dvd_mul_left k x))
  rw [oddFactorCount_mul hx.ne' (by omega)]
  omega

theorem exponent_seed_has_one_more_factor {a : ℕ} (ha : 0<a) :
    oddFactorCount a+1 ≤ oddFactorCount (2^a+1) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases pos : 0 < oddFactorCount a
    · obtain ⟨p,pr,odd,k,he⟩ := (oddFactorCount_pos_iff ha.ne').mp pos
      have kp : 0<k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at he; omega
      have smaller : k < a := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt kp
      have prev := ih k smaller kp
      have seedDiv : 2^k+1 ∣ 2^a+1 := by
        rw [he,Nat.mul_comm p k,pow_mul]
        simpa only [one_pow] using
          (pr.odd_of_ne_two odd).nat_add_dvd_pow_add_pow (x := (2:ℕ)^k) (y := 1)
      have seedLt := Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1<2) smaller) 1
      have grow := odd_factor_count_grows (by positivity) seedLt (exponent_seed_odd ha) seedDiv
      have counts : oddFactorCount a = 1 + oddFactorCount k := by
        rw [he,oddFactorCount_mul pr.ne_zero kp.ne',oddFactorCount_prime pr odd]
      omega
    · have bottom : 1 < 2^a+1 := by
        have ht : 0<2^a := by positivity
        omega
      have top := oddFactorCount_pos_of_odd bottom (exponent_seed_odd ha)
      omega

theorem exponent_factor_mersenne_bound {a c : ℕ} {S : Finset ℕ} (ha : 0<a)
    (H : Completion a c S) (ho : ∀ q ∈ S, q ≠ 2) :
    oddFactorCount a+1+oddFactorCount (sigma c) ≤ oddFactorCount c+(terminalSet S).card :=
  (Nat.add_le_add_right (exponent_seed_has_one_more_factor ha) _).trans (exponent_seed_factor_budget H ho)


private theorem list_product_two_part (l : List ℕ) :
    l.prod=2^(l.count 2)*(l.filter (· != 2)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x=2
    · subst x
      simp [ih,pow_succ]
      ring
    · simp [hx,ih]
      ring

theorem effective_exponent_bound {a c B K P : ℕ} {S : Finset ℕ} (ha : 0<a)
    (H : Completion a c S) (ho : ∀ q ∈ S, q ≠ 2) (hp : 1 ≤ P)
    (smooth : ∀ q ∈ a.primeFactors, q ≠ 2 → q ≤ P) (two : a.factorization 2 ≤ B)
    (count : (terminalSet S).card ≤ K) :
    a ≤ 2^B*P^(oddFactorCount c+K-(1+oddFactorCount (sigma c))) := by
  have bound := exponent_factor_mersenne_bound ha H ho
  have width : oddFactorCount a ≤ oddFactorCount c+K-(1+oddFactorCount (sigma c)) := by omega
  have product := list_product_two_part a.primeFactorsList
  rw [Nat.prod_primeFactorsList ha.ne',Nat.primeFactorsList_count_eq] at product
  have slopes : (a.primeFactorsList.filter (· != 2)).prod ≤ P^(oddFactorCount a) := by
    apply List.prod_le_pow_card
    intro q hq
    obtain ⟨mem,odd⟩ := List.mem_filter.mp hq
    exact smooth q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList mem,
      Nat.dvd_of_mem_primeFactorsList mem,ha.ne'⟩) (by simpa using odd)
  calc
    a = _ := product
    _ ≤ 2^B*P^(oddFactorCount a) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) two) slopes
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp width)

end Erdos1052.ForcedCore
