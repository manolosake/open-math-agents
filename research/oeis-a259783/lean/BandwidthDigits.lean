import Mathlib

namespace BandwidthDigits
open Polynomial Finset

def digit (b x i : ℕ) := x/b^i % b

noncomputable def decode (b n x : ℕ) : ℕ[X] := ofFn n fun j : Fin n => digit b x j.val

theorem sum_digits (b x n : ℕ) :
    (∑ j ∈ range n, digit b x j*b^j)= x % b^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]
    simp [digit, Nat.mul_comm]

theorem eval_decode (b n x : ℕ) : (decode b n x).eval b=x%b^n := by
  cases n with
  | zero => simp [decode,Nat.mod_one]
  | succ n =>
    have hdeg : (decode b (n+1) x).natDegree < n+1 := ofFn_natDegree_lt (Nat.succ_pos n) _
    rw [eval_eq_sum_range' hdeg b,← sum_digits]
    refine sum_congr rfl fun i hi => ?_
    rw [show (decode b (n+1) x).coeff i=digit b x i from
      ofFn_coeff_eq_val_of_lt (fun j : Fin (n+1) => digit b x j.val) (mem_range.mp hi)]

/-- Coefficients smaller than the base can be recovered from evaluation at that base. -/
theorem digit_eval (b : ℕ) (hb : 0<b) (i : ℕ) (p : ℕ[X]) (h : ∀ k, p.coeff k<b) :
    digit b (p.eval b) i = p.coeff i := by
  have split (q : ℕ[X]) : q.eval b=b*q.divX.eval b+q.coeff 0 := by
    calc
      q.eval b = (X*q.divX+C (q.coeff 0)).eval b := congrArg (eval b) (q.X_mul_divX_add.symm)
      _ = _ := by simp
  induction i generalizing p with
  | zero =>
    simp only [digit,pow_zero,Nat.div_one]
    rw [split p,Nat.mul_add_mod,Nat.mod_eq_of_lt (h 0)]
  | succ i ih =>
    have less : p.eval b/b = p.divX.eval b := by
      rw [split p,Nat.add_comm,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (h 0),zero_add]
    calc
      digit b (p.eval b) (i+1) = digit b (p.eval b/b) i := by
        simp only [digit,Nat.div_div_eq_div_mul,pow_succ']
      _ = _ := by
        rw [less,ih p.divX (fun k => by rw [coeff_divX]; exact h _),coeff_divX]

theorem digit_and (w x y i : ℕ) :
    digit (2^w) (x &&& y) i = digit (2^w) x i &&& digit (2^w) y i := by
  simp only [digit,←pow_mul,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem masked_digit (w n x c i : ℕ) (hb : 2≤2^w) (hc : c<2^w)
    (hit : x &&& (c*(((2^w)^n-1)/(2^w-1))) = x) : digit (2^w) x i ≤ c := by
  classical
  let b : ℕ := 2^w
  let f : ℕ[X] := ofFn n (fun _ : Fin n => c)
  have bound (k : ℕ) : f.coeff k ≤ c := by
    by_cases hk : k<n
    · exact le_of_eq (ofFn_coeff_eq_val_of_lt (fun _ : Fin n => c) hk)
    · rw [show f.coeff k=0 from ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]; exact Nat.zero_le _
  have ev : f.eval b = c*((b^n-1)/(b-1)) := by
    cases n with
    | zero => simp [f]
    | succ n =>
      rw [eval_eq_sum_range' (ofFn_natDegree_lt (Nat.succ_pos n) _) b,← Nat.geomSum_eq hb,
        Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [show f.coeff k=c from ofFn_coeff_eq_val_of_lt (fun _ : Fin (n+1) => c) (mem_range.mp hk)]
  calc
    digit (2^w) x i = digit (2^w) (x &&& (c*((b^n-1)/(b-1)))) i := congrArg (fun a => digit (2^w) a i) hit.symm
    _ = digit (2^w) x i &&& digit (2^w) (c*((b^n-1)/(b-1))) i := digit_and .. 
    _ ≤ digit (2^w) (c*((b^n-1)/(b-1))) i := Nat.and_le_right
    _ = f.coeff i := by rw [←ev]; exact digit_eval _ (by omega) i f fun k => (bound k).trans_lt hc
    _ ≤ c := bound i

end BandwidthDigits
