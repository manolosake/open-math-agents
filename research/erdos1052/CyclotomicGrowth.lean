import research.erdos1052.CyclotomicTerminals

/-!
# Prime powers in an index of a small cyclotomic value

For every exact primary divisor p^(k+1) of n, the value Φ_n(2) is at
least p^k (p−1). Thus n divides (2V)! whenever Φ_n(2) ≤ V. The proof
uses the real upper and lower bounds on cyclotomic values, followed by
the expansion identities at the prime p. It works at the exceptional
primitive-divisor index 6 as well.
-/

namespace Erdos1052.ForcedCore

open Polynomial

private theorem real_cyclotomic_two (n : ℕ) :
    (cyclotomicAtTwo n : ℝ) = (cyclotomic n ℝ).eval 2 := by
  unfold cyclotomicAtTwo
  rw [Nat.cast_natAbs,abs_of_pos (cyclotomic_pos' n (by norm_num : (1:ℤ)<2))]
  simpa using (cyclotomic.eval_apply (2:ℤ) n (algebraMap ℤ ℝ)).symm

private theorem repeated_cyclotomic_eval {p : ℕ} (hp : p.Prime) (m k : ℕ) (x : ℝ) :
    (cyclotomic ((m*p)*p^k) ℝ).eval x = (cyclotomic (m*p) ℝ).eval (x^(p^k)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have div : p ∣ (m*p)*p^k := dvd_mul_of_dvd_left (dvd_mul_left p m) _
    rw [pow_succ,← mul_assoc (m*p) (p^k) p,
      ← cyclotomic_expand_eq_cyclotomic hp div ℝ,expand_eval,ih,← pow_mul]
    rw [Nat.mul_comm p]

private theorem cyclotomic_prime_step {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (cop : ¬ p ∣ m)
    {x : ℝ} (hx : 2 ≤ x) :
    x^(p-2)*(x-1) ≤ (cyclotomic (m*p) ℝ).eval x := by
  let L := x^(p-2)*(x-1)
  have xp : 1<x := by linarith
  have hp0 : 1≤x^(p-2) := one_le_pow₀ xp.le
  have Lpos : 1≤L := one_le_mul_of_one_le_of_one_le hp0 (by linarith)
  have pform : p = (p-2)+2 := by have := hp.two_le; omega
  have algebra : (x+1)*L ≤ x^p-1 := by
    conv_rhs => rw [pform,pow_add]
    dsimp [L]
    nlinarith
  have xp' : 1<x^p := one_lt_pow₀ xp hp.ne_zero
  have eq := congrArg (Polynomial.eval x) (cyclotomic_expand_eq_cyclotomic_mul hp cop ℝ)
  rw [expand_eval,eval_mul] at eq
  have low := sub_one_pow_totient_le_cyclotomic_eval xp' m
  have up := cyclotomic_eval_le_add_one_pow_totient xp m
  have mulBound : ((x+1)*L)^m.totient ≤ (x+1)^m.totient*(cyclotomic (m*p) ℝ).eval x := by
    calc
      _ ≤ (x^p-1)^m.totient := pow_le_pow_left₀ (by positivity) algebra _
      _ ≤ _ := low
      _ = _ := eq
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right up (cyclotomic_pos' _ xp).le
  rw [mul_pow] at mulBound
  have powBound := le_of_mul_le_mul_left mulBound (by positivity : 0<(x+1)^m.totient)
  have le : L^1 ≤ L^m.totient := pow_le_pow_right₀ Lpos (Nat.totient_pos.mpr hm)
  simpa only [pow_one] using le.trans powBound

theorem primary_totient_le_cyclotomic {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (cop : ¬p ∣ m)
    (k : ℕ) :
    p^k*(p-1) ≤ cyclotomicAtTwo ((m*p)*p^k) := by
  let t := p^k
  let x := 2^t
  have tp : 0<t := pow_pos hp.pos _
  have xlarge : t<x := Nat.lt_two_pow_self
  have two : 2≤x := by omega
  have psize : p-1 ≤ x^(p-2) := by
    have small := @Nat.lt_two_pow_self (p-2)
    have monotone := Nat.pow_le_pow_left two (p-2)
    have := hp.two_le
    omega
  have natBound := Nat.mul_le_mul (show t ≤ x-1 by omega) psize
  have realBound : (t:ℝ)*((p-1:ℕ):ℝ) ≤ (x:ℝ)^(p-2)*((x:ℝ)-1) := by
    rw [mul_comm ((x:ℝ)^(p-2)),← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1≤x)]
    exact_mod_cast natBound
  have growth := cyclotomic_prime_step hp hm cop (by exact_mod_cast two : (2:ℝ)≤x)
  have final := realBound.trans growth
  have hcast : ((p^k*(p-1):ℕ):ℝ) ≤ (cyclotomicAtTwo ((m*p)*p^k) : ℝ) := by
    rw [real_cyclotomic_two,repeated_cyclotomic_eval hp m k]
    simpa only [Nat.cast_mul, x,t,Nat.cast_pow,Nat.cast_ofNat] using final
  exact_mod_cast hcast

theorem index_dvd_factorial_of_cyclotomic_le {n V : ℕ} (hn : 0<n) (small : cyclotomicAtTwo n ≤ V) :
    n ∣ (2*V).factorial := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp div
  by_cases hzero : j=0
  · simp [hzero]
  have pd : p ∣ n := (dvd_pow_self p hzero).trans div
  have ep := hp.factorization_pos_of_dvd hn.ne' pd
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change n.factorization p = k+1 at eq
  let m := ordCompl[p] n
  have decomp : (m*p)*p^k=n := by
    calc
      _ = p^(k+1)*m := by rw [pow_succ]; ring
      _ = n := by rw [← eq]; exact Nat.ordProj_mul_ordCompl_eq_self n p
  have lower := primary_totient_le_cyclotomic hp (Nat.ordCompl_pos p hn.ne') (Nat.not_dvd_ordCompl hp hn.ne') k
  rw [decomp] at lower
  have le := (hp.pow_dvd_iff_le_factorization hn.ne').mp div
  rw [eq] at le
  have half : p ≤ 2*(p-1) := by have := hp.two_le; omega
  have last : p^(k+1) ≤ 2*V := calc
    _ = p^k*p := pow_succ ..
    _ ≤ p^k*(2*(p-1)) := Nat.mul_le_mul_left _ half
    _ = 2*(p^k*(p-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (lower.trans small)
  exact Nat.dvd_factorial (pow_pos hp.pos j) ((Nat.pow_le_pow_right hp.pos le).trans last)

end Erdos1052.ForcedCore
