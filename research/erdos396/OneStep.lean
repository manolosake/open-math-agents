import Mathlib

/-!
# Extending the A375077 witnesses by one descending factor

For the previously published witnesses n at k = 1, …, 16, the next descending
factor prevents the product from dividing the central binomial coefficient.
Each certificate gives a prime, the exact exponent in the extended product,
and the exact exponent in the binomial coefficient. The k = 1 extension has
a zero factor. The conclusions concern these particular witnesses.

The witness values and their attributions are from Ralf Stephan’s OEIS entry A375077
(https://oeis.org/A375077). Contributors include Chai Wah Wu, Max Alekseyev,
Sharvil Kesarwani, and Justin Dehorty. The k = 16 value is Dehorty's.
@Genbox used Kummer's formula to certify the positive cases in PR #33715.
Here the same formula tests the failed extensions. The primality checks use
Mathlib's Lucas criterion with explicit factorizations of p−1.
-/

namespace Erdos396.OneStep

open Finset

/-- Kummer carries at the powers below an explicit exponent bound. -/
def carries (n p b : ℕ) : ℕ :=
  ((Ico 1 b).filter fun i => p^i ≤ n%p^i+n%p^i).card

theorem factorization_central {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p (n+n) < b) :
    n.centralBinom.factorization p = carries n p b := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  rfl

/-- A prime power in the product exceeding the number of carries rules out the candidate. -/
theorem obstruction {n len p e b : ℕ} (hp : p.Prime) (hb : Nat.log p (n+n) < b)
    (hprod : p^e ∣ n.descFactorial len) (hmiss : carries n p b < e) :
    ¬ n.descFactorial len ∣ n.centralBinom := by
  intro h
  have hv := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp (hprod.trans h)
  rw [factorization_central hp hb] at hv
  omega

private theorem prime_mem_factors {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (hf : ∀ p ∈ f, Nat.Prime p) (hd : q ∣ f.prod) : q ∈ f := by
  induction f with
  | nil =>
    have h1 : q = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact (hq.ne_one h1).elim
  | cons p f ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hf p (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) h))

private theorem pow_eq_binary {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a^n = npowBinRec n a := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [pow_succ, ih, npowBinRec_succ]

private theorem checkLucas (p a : ℕ) (f : List ℕ) (hprod : f.prod=p-1)
    (hf : ∀ q ∈ f, Nat.Prime q) (ha : npowBinRec (p-1) (a : ZMod p) = 1)
    (ht : ∀ q ∈ f, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ((pow_eq_binary _ _).trans ha)
  intro q hq hd
  rw [pow_eq_binary]
  exact ht q (prime_mem_factors hq f hf (hprod ▸ hd))

private theorem prime_1139869 : Nat.Prime 1139869 := by
  apply checkLucas 1139869 10 [2, 2, 3, 3, 31663] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 31663)
  · decide +kernel
  · decide +kernel

private theorem prime_11236669 : Nat.Prime 11236669 := by
  apply checkLucas 11236669 10 [2, 2, 3, 59, 59, 269] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 59)
      | exact (by norm_num : Nat.Prime 269)
  · decide +kernel
  · decide +kernel

private theorem prime_339949243 : Nat.Prime 339949243 := by
  apply checkLucas 339949243 3 [2, 3, 3, 83, 139, 1637] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 83)
      | exact (by norm_num : Nat.Prime 139)
      | exact (by norm_num : Nat.Prime 1637)
  · decide +kernel
  · decide +kernel

private theorem prime_9995567 : Nat.Prime 9995567 := by
  apply checkLucas 9995567 5 [2, 7, 101, 7069] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 7)
      | exact (by norm_num : Nat.Prime 101)
      | exact (by norm_num : Nat.Prime 7069)
  · decide +kernel
  · decide +kernel

private theorem prime_19407337 : Nat.Prime 19407337 := by
  apply checkLucas 19407337 5 [2, 2, 2, 3, 13, 17, 3659] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 13)
      | exact (by norm_num : Nat.Prime 17)
      | exact (by norm_num : Nat.Prime 3659)
  · decide +kernel
  · decide +kernel

private theorem prime_1824289679 : Nat.Prime 1824289679 := by
  apply checkLucas 1824289679 7 [2, 47, 19407337] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 47)
      | exact prime_19407337
  · decide +kernel
  · decide +kernel

private theorem prime_271471 : Nat.Prime 271471 := by
  apply checkLucas 271471 3 [2, 3, 5, 9049] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 5)
      | exact (by norm_num : Nat.Prime 9049)
  · decide +kernel
  · decide +kernel

private theorem prime_36920057 : Nat.Prime 36920057 := by
  apply checkLucas 36920057 3 [2, 2, 2, 17, 271471] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 17)
      | exact prime_271471
  · decide +kernel
  · decide +kernel

private theorem prime_516880799 : Nat.Prime 516880799 := by
  apply checkLucas 516880799 7 [2, 7, 36920057] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 7)
      | exact prime_36920057
  · decide +kernel
  · decide +kernel

private theorem prime_5048891644633 : Nat.Prime 5048891644633 := by
  apply checkLucas 5048891644633 10 [2, 2, 2, 3, 11, 37, 516880799] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 11)
      | exact (by norm_num : Nat.Prime 37)
      | exact prime_516880799
  · decide +kernel
  · decide +kernel

private theorem prime_325217 : Nat.Prime 325217 := by
  apply checkLucas 325217 3 [2, 2, 2, 2, 2, 10163] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 10163)
  · decide +kernel
  · decide +kernel

private theorem prime_39013537 : Nat.Prime 39013537 := by
  apply checkLucas 39013537 5 [2, 2, 2, 2, 2, 3, 19, 73, 293] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 19)
      | exact (by norm_num : Nat.Prime 73)
      | exact (by norm_num : Nat.Prime 293)
  · decide +kernel
  · decide +kernel

private theorem prime_390135371 : Nat.Prime 390135371 := by
  apply checkLucas 390135371 2 [2, 5, 39013537] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 5)
      | exact prime_39013537
  · decide +kernel
  · decide +kernel

private theorem prime_10901899 : Nat.Prime 10901899 := by
  apply checkLucas 10901899 2 [2, 3, 3, 3, 7, 151, 191] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 3)
      | exact (by norm_num : Nat.Prime 7)
      | exact (by norm_num : Nat.Prime 151)
      | exact (by norm_num : Nat.Prime 191)
  · decide +kernel
  · decide +kernel

private theorem prime_12013892699 : Nat.Prime 12013892699 := by
  apply checkLucas 12013892699 2 [2, 19, 29, 10901899] (by decide)
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first
      | exact (by norm_num : Nat.Prime 2)
      | exact (by norm_num : Nat.Prime 19)
      | exact (by norm_num : Nat.Prime 29)
      | exact prime_10901899
  · decide +kernel
  · decide +kernel

/-- A failed extension, its obstructing prime, and the two exponents. -/
structure Certificate where
  k : ℕ
  n : ℕ
  prime : ℕ
  required : ℕ
  actual : ℕ
  bound : ℕ
  deriving DecidableEq

/-- Each entry can be verified from six small natural-number inputs. -/
def certificates : List Certificate := [
  ⟨2, 2480, 2477, 1, 0, 2⟩,
  ⟨3, 8178, 61, 1, 0, 3⟩,
  ⟨4, 45153, 2, 8, 6, 17⟩,
  ⟨4, 45153, 11287, 1, 0, 2⟩,
  ⟨5, 3648841, 31729, 1, 0, 2⟩,
  ⟨6, 7979090, 1139869, 1, 0, 2⟩,
  ⟨7, 101130029, 11236669, 1, 0, 2⟩,
  ⟨8, 339949252, 339949243, 1, 0, 2⟩,
  ⟨9, 1019547844, 2, 13, 12, 31⟩,
  ⟨9, 1019547844, 9995567, 1, 0, 2⟩,
  ⟨10, 17609764994, 4079, 1, 0, 3⟩,
  ⟨10, 17609764994, 35099, 1, 0, 3⟩,
  ⟨11, 1070858041585, 1824289679, 1, 0, 2⟩,
  ⟨12, 5048891644646, 5048891644633, 1, 0, 2⟩,
  ⟨13, 18253129921842, 84239, 1, 0, 3⟩,
  ⟨14, 359503904702190, 325217, 1, 0, 3⟩,
  ⟨15, 2394789405254721, 390135371, 1, 0, 2⟩,
  ⟨16, 20021368432952099, 39679, 1, 0, 4⟩,
  ⟨16, 20021368432952099, 12013892699, 1, 0, 2⟩
]

private theorem certificates_prime : ∀ c ∈ certificates, Nat.Prime c.prime := by
  intro c h
  simp only [certificates, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact (by norm_num : Nat.Prime 2)
    | exact (by norm_num : Nat.Prime 61)
    | exact (by norm_num : Nat.Prime 2477)
    | exact (by norm_num : Nat.Prime 4079)
    | exact (by norm_num : Nat.Prime 11287)
    | exact (by norm_num : Nat.Prime 31729)
    | exact (by norm_num : Nat.Prime 35099)
    | exact (by norm_num : Nat.Prime 39679)
    | exact (by norm_num : Nat.Prime 84239)
    | exact prime_325217
    | exact prime_1139869
    | exact prime_9995567
    | exact prime_11236669
    | exact prime_339949243
    | exact prime_390135371
    | exact prime_1824289679
    | exact prime_12013892699
    | exact prime_5048891644633

/-- All numerical entries record exact valuations on both sides. -/
private theorem arithmetic_checked : ∀ c ∈ certificates,
    Nat.log c.prime (c.n+c.n) < c.bound ∧
    c.prime^c.required ∣ c.n.descFactorial (c.k+2) ∧
    ¬ c.prime^(c.required+1) ∣ c.n.descFactorial (c.k+2) ∧
    carries c.n c.prime c.bound = c.actual ∧ c.actual<c.required := by
  decide +kernel

theorem valuations {c : Certificate} (hc : c ∈ certificates) :
    c.n.centralBinom.factorization c.prime = c.actual ∧
    c.prime^c.required ∣ c.n.descFactorial (c.k+2) ∧
    ¬ c.prime^(c.required+1) ∣ c.n.descFactorial (c.k+2) := by
  obtain ⟨hb,hd,hn,ha,_⟩ := arithmetic_checked c hc
  exact ⟨(factorization_central (certificates_prime c hc) hb).trans ha,hd,hn⟩

theorem fails {c : Certificate} (hc : c ∈ certificates) :
    ¬ c.n.descFactorial (c.k+2) ∣ c.n.centralBinom := by
  obtain ⟨hb,hd,_,ha,hl⟩ := arithmetic_checked c hc
  exact obstruction (certificates_prime c hc) hb hd (ha.trans_lt hl)

/-- All sixteen (k,n) pairs are in the order of the OEIS sequence. -/
def witnesses : List (ℕ × ℕ) := (1,2) :: (certificates.map fun c => (c.k,c.n)).eraseDups

/-- None of the listed n can be reused at k+1. -/
theorem no_published_extension {k n : ℕ} (h : (k,n) ∈ witnesses) :
    ¬ n.descFactorial (k+2) ∣ n.centralBinom := by
  rcases List.mem_cons.mp h with h | h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    decide
  · rw [List.mem_eraseDups] at h
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact fails hc

/-- Justin Dehorty's k=16 witness does not extend to k=17. -/
theorem sixteen_does_not_extend :
    ¬ (20021368432952099 : ℕ).descFactorial 18 ∣ Nat.centralBinom 20021368432952099 :=
  no_published_extension (k := 16) (by decide +kernel)


/-- Excluding one extra factor also excludes every longer product at the same n. -/
theorem no_later_reuse {k n t : ℕ} (h : (k,n) ∈ witnesses) (ht : k<t) :
    ¬ n.descFactorial (t+1) ∣ n.centralBinom := by
  have mono (i j : ℕ) (hij : i ≤ j) : n.descFactorial i ∣ n.descFactorial j := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact ih.trans (by rw [Nat.descFactorial_succ]; exact dvd_mul_left _ _)
  exact fun hd => no_published_extension h ((mono (k+2) (t+1) (by omega)).trans hd)

/-- The same prime excludes every endpoint whose 18-number window contains n₁₆−17
    between that multiple and n₁₆ itself. -/
theorem excluded_near_sixteen {n : ℕ} (hl : 20021368432952082 ≤ n)
    (hu : n ≤ 20021368432952099) : ¬ n.descFactorial 18 ∣ n.centralBinom := by
  have check : ∀ j : Fin 18, let x := 20021368432952082+j.val
      Nat.log 39679 (x+x)<4 ∧ 39679^1 ∣ x.descFactorial 18 ∧ carries x 39679 4 < 1 := by
    decide +kernel
  have h := check ⟨n-20021368432952082,by omega⟩
  dsimp only at h
  rw [show 20021368432952082+(n-20021368432952082)=n by omega] at h
  exact obstruction (by norm_num : Nat.Prime 39679) h.1 h.2.1 h.2.2

end Erdos396.OneStep
