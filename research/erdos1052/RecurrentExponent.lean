import research.erdos1052.RecurrentShiftPrimes
import research.erdos1052.FermatSeed

/-!
# Divisors recurring in the exponent seeds

For a fixed core and a stabilized sequence with finitely many Mersenne
primes in the limit, every odd integer dividing 2^a+1 infinitely often
divides one fixed integer. Its non-core factors come from support primes
whose unique copy is unused by every fixed shift. In particular, for an
exponent d whose odd multiples recur, 2^d+1 divides that same integer.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

theorem recurrent_exponent_seed_prime {c t : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (pr : t.Prime) (odd : t ≠ 2) (outside : ¬t ∣ c)
    (often : ∃ᶠ n in atTop, t ∣ 2^(a n)+1) : t ∈ unusedShiftPrimes c L := by
  obtain ⟨i,hi,ht⟩ := (often.and_eventually (hs t)).exists
  have tmem : t ∈ L := by
    apply ht.mp
    apply seed_forced_prime (H i) (Finset.empty_subset _) hi pr odd outside
    exact dvd_mul_of_dvd_left (dvd_mul_right t _) _
  have free (D : Finset ℕ) (sub : (D : Set ℕ) ⊆ L) : ¬t ∣ sigma c*shifts D := by
    obtain ⟨n,hn,hd⟩ := (often.and_eventually (stable_finite_subset hs sub)).exists
    have no := seed_odd_budget (H n) hd hn pr odd
    rw [if_neg outside] at no
    intro hdvd
    apply no
    change t^2 ∣ t*sigma c*shifts D
    simpa only [pow_two,mul_assoc] using Nat.mul_dvd_mul_left t hdvd
  refine ⟨tmem,?_,?_⟩
  · simpa [shifts] using free ∅ (by simp)
  · intro q hq hd
    apply free {q} (by simpa using hq)
    exact dvd_mul_of_dvd_right (by simpa [shifts] using hd) _

theorem recurrent_odd_seed_dvd {c K : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (hL : LimitingSupport c L) (hf : (unusedShiftPrimes c L).Finite)
    (hK : Odd K) (often : ∃ᶠ n in atTop, K ∣ 2^(a n)+1) :
    K ∣ c*supportProd hf.toFinset := by
  classical
  obtain ⟨i,hi⟩ := often.exists
  have hc := (H i).core_pos
  have hS : 0 < supportProd (S i) := Finset.prod_pos fun q hq => ((H i).primes q hq).1.pos
  have hT : 0 < supportProd hf.toFinset := Finset.prod_pos fun q hq =>
    (hL.primes q (hf.mem_toFinset.mp hq).1).1.pos
  have seed : K ∣ 2*(2^(a i)*c)*supportProd (S i) :=
    (dvd_mul_of_dvd_left (dvd_mul_right K (sigma c)) (shifts ∅)).trans
      (seedProduct_dvd (H i) (Finset.empty_subset _) hi)
  have cap := (Nat.factorization_le_iff_dvd hK.pos.ne' (by positivity)).mpr seed
  apply (Nat.factorization_le_iff_dvd hK.pos.ne' (mul_pos hc hT).ne').mp
  intro t
  by_cases pt : t.Prime
  · by_cases dt : t ∣ K
    · have odd : t ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr hK) (even_iff_two_dvd.mpr dt)
      have val := cap t
      rw [odd_valuation (H i) odd] at val
      rw [Nat.factorization_mul hc.ne' hT.ne',Finsupp.add_apply]
      by_cases tc : t ∣ c
      · have absent : t ∉ S i := fun hm => ((H i).primes t hm).2 tc
        rw [if_neg absent] at val
        omega
      · have mem := recurrent_exponent_seed_prime H hs pt odd tc (often.mono fun _ hn => dt.trans hn)
        have td : t ∣ supportProd hf.toFinset := Finset.dvd_prod_of_mem id (hf.mem_toFinset.mpr mem)
        have hv := pt.factorization_pos_of_dvd hT.ne' td
        split at val <;> omega
    · simp [Nat.factorization_eq_zero_of_not_dvd dt]
  · simp [Nat.factorization_eq_zero_of_not_prime K pt]

theorem recurrent_odd_multiple_dvd {c d : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (hL : LimitingSupport c L) (hf : (unusedShiftPrimes c L).Finite) (hd : 0 < d)
    (often : ∃ᶠ n in atTop, ∃ m : ℕ, Odd m ∧ a n = d*m) :
    2^d+1 ∣ c*supportProd hf.toFinset := by
  have odd : Odd (2^d+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    exact ⟨2^k,by rw [pow_succ]; omega⟩
  apply recurrent_odd_seed_dvd H hs hL hf odd
  apply often.mono
  rintro n ⟨m,hm,e⟩
  simpa only [e,pow_mul,one_pow] using
    (hm.nat_add_dvd_pow_add_pow (x := (2:ℕ)^d) (y := 1))

theorem finite_mersennes_bound_recurrent_exponents {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (hs : SupportStabilizes S L)
    (hL : LimitingSupport c L) (hm : (mersenneSupport L).Finite) :
    ∃ M : ℕ, 0 < M ∧
      (∀ K : ℕ, Odd K → (∃ᶠ n in atTop, K ∣ 2^(a n)+1) → K ∣ M) ∧
      ∀ d : ℕ, 0 < d → (∃ᶠ n in atTop, ∃ m : ℕ, Odd m ∧ a n = d*m) → 2^d+1 ≤ M := by
  let hf := finite_mersennes_finite_unused (H 0).core_pos hL hm
  have hT : 0 < supportProd hf.toFinset := Finset.prod_pos fun q hq =>
    (hL.primes q (hf.mem_toFinset.mp hq).1).1.pos
  have hM := mul_pos (H 0).core_pos hT
  exact ⟨_,hM,fun _ ho h => recurrent_odd_seed_dvd H hs hL hf ho h,
    fun _ hd h => Nat.le_of_dvd hM (recurrent_odd_multiple_dvd H hs hL hf hd h)⟩


theorem gcd_subsequence_of_bounded_recurrence {v : ℕ → ℕ} {M : ℕ} (odd : ∀ n, Odd (v n))
    (bound : ∀ d : ℕ, Odd d → (∃ᶠ n in atTop, d ∣ v n) → d ∣ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j : ℕ, i < j → Nat.gcd (v (φ i)) (v (φ j)) ∣ M := by
  classical
  have row (i : ℕ) : ∀ᶠ n : ℕ in atTop, Nat.gcd (v i) (v n) ∣ M := by
    have one (d : ℕ) (hd : d ∈ (v i).divisors) : ∀ᶠ n : ℕ in atTop, d ∣ v n → d ∣ M := by
      by_cases h : ∃ᶠ n in atTop, d ∣ v n
      · exact Eventually.of_forall fun _ _ => bound d ((odd i).of_dvd_nat (Nat.mem_divisors.mp hd).1) h
      · exact (not_frequently.mp h).mono fun _ hn dvd => False.elim (hn dvd)
    filter_upwards [(eventually_all_finset (v i).divisors).mpr one] with n hn
    exact hn _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,(odd i).pos.ne'⟩) (Nat.gcd_dvd_right ..)
  have advance (k : ℕ) : ∃ n : ℕ, k < n ∧ ∀ i ≤ k, Nat.gcd (v i) (v n) ∣ M := by
    obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop k).and
      ((eventually_all_finset (Finset.range (k+1))).mpr (fun i _ => row i))).exists
    exact ⟨n,hn,fun i hi => h i (Finset.mem_range.mpr (by omega))⟩
  choose f lt good using advance
  let φ (n : ℕ) := f^[n] 0
  have next (n : ℕ) : φ (n+1) = f (φ n) := Function.iterate_succ_apply' f n 0
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => (next n) ▸ lt (φ n)
  refine ⟨φ,hφ,?_⟩
  intro i j hij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [next]
  exact good (φ k) (φ i) (hφ.monotone (by omega))

theorem finite_mersennes_separate_seed_factors {c : ℕ} {a : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {L : Set ℕ} (H : ∀ n, Completion (a n) c (S n)) (ha : ∀ n, 0 < a n)
    (hs : SupportStabilizes S L) (hL : LimitingSupport c L) (hm : (mersenneSupport L).Finite) :
    ∃ (M : ℕ) (φ : ℕ → ℕ), 0 < M ∧ StrictMono φ ∧
      ∀ i j : ℕ, i < j → Nat.gcd (2^(a (φ i))+1) (2^(a (φ j))+1) ∣ M := by
  obtain ⟨M,hM,recurs,_⟩ := finite_mersennes_bound_recurrent_exponents H hs hL hm
  have odd (n : ℕ) : Odd (2^(a n)+1) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (ha n).ne'
    exact ⟨2^k,by rw [hk,pow_succ]; omega⟩
  obtain ⟨φ,hφ,pairs⟩ := gcd_subsequence_of_bounded_recurrence odd recurs
  exact ⟨M,φ,hM,hφ,pairs⟩

end Erdos1052.ForcedCore
