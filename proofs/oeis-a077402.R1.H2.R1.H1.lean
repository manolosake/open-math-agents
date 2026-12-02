import OMAReductions.R_oeis_a077402_R1_H2_R1
import Mathlib

/-! A symmetric expansion with nonnegative coefficients that has the same value
and length as a canonical palindrome already has its canonical digits. To peel
off an outer pair, the low digit comparison gives one inequality and the high
digit comparison gives the other. The argument works in every base at least two. -/

namespace TernaryReverseAdd
open OMA.S_oeis_a077402

theorem symmetric_unique {b : ℕ} (hb : 1 < b) {raw canon : List ℕ}
    (hp : raw.Palindrome) (hq : canon.Palindrome) (len : raw.length = canon.length)
    (bounded : ∀ x ∈ canon, x < b) (eqv : Nat.ofDigits b raw = Nat.ofDigits b canon) :
    raw = canon := by
  induction hp generalizing canon with
  | nil => simpa using len.symm
  | singleton x =>
    cases hq with
    | nil => simp at len
    | singleton y => simpa using eqv
    | cons_concat y ys => simp at len
  | @cons_concat x xs p ih =>
    cases hq with
    | nil => simp at len
    | singleton y => simp at len
    | @cons_concat y ys q =>
      have innerLen : xs.length = ys.length := by simpa using len
      have small : y < b := bounded y (by simp)
      have digits : ∀ i ∈ ys, i < b := fun i hi => bounded i (by simp [hi])
      have lower : y ≤ x := by
        have t := congrArg (· % b) eqv
        simp only [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small] at t
        exact t ▸ Nat.mod_le _ _
      have top : Nat.ofDigits b ((y :: ys) ++ [y]) <
          b ^ (y :: ys).length * (y + 1) := by
        have bound := Nat.ofDigits_lt_base_pow_length hb (l := y :: ys)
          (by simpa only [List.mem_cons, forall_eq_or_imp] using And.intro small digits)
        rw [Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.mul_succ]
        omega
      have high : b ^ (x :: xs).length * x ≤ Nat.ofDigits b ((x :: xs) ++ [x]) := by
        rw [Nat.ofDigits_append, Nat.ofDigits_singleton]
        omega
      change Nat.ofDigits b ((x :: xs) ++ [x]) = Nat.ofDigits b ((y :: ys) ++ [y]) at eqv
      rw [eqv] at high
      simp only [List.length_cons,innerLen] at high top
      have upper : x ≤ y := by
        by_contra! hx
        exact (Nat.mul_le_mul_left (b ^ (ys.length+1)) hx).not_gt (high.trans_lt top)
      obtain rfl := Nat.le_antisymm upper lower
      have inside : Nat.ofDigits b xs = Nat.ofDigits b ys := by
        simp only [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton,
          List.length_cons,innerLen] at eqv
        nlinarith
      rw [ih q innerLen digits inside]

private theorem value_sum {u v : List ℕ} (h : u.length = v.length) :
    Nat.ofDigits 3 (List.zipWith (· + ·) u v) = Nat.ofDigits 3 u + Nat.ofDigits 3 v := by
  induction u generalizing v with
  | nil =>
    have : v = [] := by simpa using h.symm
    simp [this]
  | cons a s ih =>
    cases v with
    | nil => simp at h
    | cons c t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, Nat.ofDigits_cons, ih h]
      omega

private theorem low_digit_of_growth (n : ℕ) (pal : isPalBase3 (revAdd3 n))
    (different : (Nat.digits 3 (revAdd3 n)).length ≠ (Nat.digits 3 n).length) :
    revAdd3 n % 3 = 1 := by
  let s := revAdd3 n
  let d := Nat.digits 3 n
  have hdigit : ∀ a ∈ d.reverse, a < 3 := fun a ha =>
    Nat.digits_lt_base (by decide : 1 < 3) (List.mem_reverse.mp ha)
  have valBound : s < 2 * 3^d.length := by
    have h := Nat.lt_base_pow_length_digits (b := 3) (m := n) (by decide)
    have hr := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3) hdigit
    simp only [List.length_reverse] at hr
    change n < 3^d.length at h
    change n + Nat.ofDigits 3 d.reverse < _
    omega
  have monotone : d.length ≤ (Nat.digits 3 s).length :=
    Nat.le_length_digits_le 3 n s (Nat.le_add_right _ _)
  have distinct : (Nat.digits 3 s).length ≠ d.length := different
  have hbig : d.length < (Nat.digits 3 s).length := lt_of_le_of_ne monotone distinct.symm
  have spos : s ≠ 0 := by intro eq; simp [eq] at hbig
  let tail := Nat.digits 3 (s/3)
  have hd : Nat.digits 3 s = s%3 :: tail := Nat.digits_eq_cons_digits_div (by decide) spos
  have hr : Nat.digits 3 s = tail.reverse ++ [s%3] := by
    change (Nat.digits 3 s).reverse = Nat.digits 3 s at pal
    simpa only [hd,List.reverse_cons] using pal.symm
  have ev := Nat.ofDigits_digits 3 s
  rw [hr,Nat.ofDigits_append,Nat.ofDigits_singleton,List.length_reverse] at ev
  rw [hd,List.length_cons] at hbig
  have powers : 3^d.length ≤ 3^tail.length :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have lower := Nat.base_pow_length_digits_le 3 s (by decide) spos
  rw [hd,List.length_cons,pow_succ] at lower
  have short := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 3) (l := tail.reverse)
    (fun a ha => Nat.digits_lt_base (by decide : 1 < 3) (List.mem_reverse.mp ha))
  simp only [List.length_reverse] at short
  have nz : s%3 ≠ 0 := by
    intro hz
    rw [hz,Nat.mul_zero,Nat.add_zero] at ev
    omega
  change s%3 = 1
  by_contra ne
  have two : 2 ≤ s%3 := by omega
  have mul := Nat.mul_le_mul powers two
  omega

end TernaryReverseAdd

open OMA.S_oeis_a077402 in
theorem OMA.solution : OMA.R_oeis_a077402_R1_H2_R1.H1 := by
  intro n pal
  dsimp only
  refine ⟨?_, TernaryReverseAdd.low_digit_of_growth n pal⟩
  intro len
  let d := Nat.digits 3 n
  let r := List.zipWith (· + ·) d d.reverse
  have symm : r.Palindrome := by
    apply List.Palindrome.of_reverse_eq
    dsimp only [r]
    rw [List.reverse_zipWith (by simp),List.reverse_reverse,List.zipWith_comm_of_comm Nat.add_comm]
  have value : Nat.ofDigits 3 r = revAdd3 n := by
    rw [show Nat.ofDigits 3 r = _ from TernaryReverseAdd.value_sum (by simp : d.length = d.reverse.length)]
    simp only [d,revAdd3,Nat.ofDigits_digits]
  have same : r = Nat.digits 3 (revAdd3 n) := by
    apply TernaryReverseAdd.symmetric_unique (by decide : 1 < 3) symm (List.Palindrome.of_reverse_eq pal)
    · simpa [r,d] using len.symm
    · exact fun i hi => Nat.digits_lt_base (by decide) hi
    · rw [Nat.ofDigits_digits]
      exact value
  change ∀ a ∈ r, a < 3
  rw [same]
  exact fun a ha => Nat.digits_lt_base (by decide) ha
