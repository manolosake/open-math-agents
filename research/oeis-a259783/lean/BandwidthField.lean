import BandwidthBounds

namespace BandwidthField
open BandwidthDigits Polynomial

noncomputable abbrev reduce (f : ℕ[X]) : (ZMod 5)[X] := f.map (Nat.castRingHom (ZMod 5))

private theorem linear_digits {b c : ℕ} (hb : 0<b) (f g : ℕ[X])
    (small : ∀ k, c*f.coeff k+g.coeff k<b) (i : ℕ) :
    digit b (c*f.eval b+g.eval b) i = c*f.coeff i+g.coeff i := by
  have h := digit_eval b hb i (C c*f+g) (fun k => by simpa only [coeff_add,coeff_C_mul] using small k)
  simpa only [eval_add,eval_mul,eval_C,coeff_add,coeff_C_mul] using h

/-- A radix integer identity modulo a base power certifies the truncated polynomial identity
over the field, once all convolution lanes are small. -/
theorem truncated {b L N : ℕ} (hb : 0<b) (length : N≤L) (s q p w : ℕ[X])
    (small : ∀ k, (s*q).coeff k<b) (rhs : ∀ k, 5*w.coeff k+p.coeff k < b)
    (identity : (s.eval b*q.eval b) % b^L = 5*w.eval b+p.eval b) :
    X^N ∣ reduce s*reduce q-reduce p := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  have e := congrArg (fun z => digit b z i) identity
  change digit b ((s.eval b*q.eval b)%b^L) i = _ at e
  rw [digit_mod_prefix (hi.trans_le length),←eval_mul,digit_eval b hb i (s*q) small,
    linear_digits hb w p rhs i] at e
  rw [coeff_sub,sub_eq_zero,←Polynomial.map_mul,coeff_map,coeff_map]
  have cast := congrArg (fun n : ℕ => (n:ZMod 5)) e
  simpa [show (5:ZMod 5)=0 by decide] using cast

/-- An exact radix identity for two integer products yields a Bézout identity in the field. -/
theorem bezout {b : ℕ} (hb : 0<b) (u v p q w : ℕ[X])
    (small : ∀ k, (u*p+v*q).coeff k < b)
    (rhs : ∀ k, 5*w.coeff k+(1:ℕ[X]).coeff k < b)
    (identity : u.eval b*p.eval b+v.eval b*q.eval b = 5*w.eval b+1) :
    IsCoprime (reduce p) (reduce q) := by
  refine ⟨reduce u,reduce v,?_⟩
  ext i
  have e := congrArg (fun z => digit b z i) identity
  change digit b (u.eval b*p.eval b+v.eval b*q.eval b) i = _ at e
  rw [←eval_mul,←eval_mul,←eval_add,digit_eval b hb i (u*p+v*q) small] at e
  have singleton : (1:ℕ[X]).eval b=1 := by simp
  rw [←singleton,linear_digits hb w 1 rhs i] at e
  rw [←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_add,coeff_map]
  have cast := congrArg (fun n : ℕ => (n:ZMod 5)) e
  simpa [coeff_one,show (5:ZMod 5)=0 by decide] using cast

end BandwidthField
