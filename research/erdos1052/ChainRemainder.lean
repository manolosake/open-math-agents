import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Bounded remainders on a binary prime chain

If q(n+1)+1 = 2^e(n) q(n), positive remainders d in [1,v] satisfying
d(n+1)+v = 2^e(n) d(n) would determine every subsequent exponent.
A repeated remainder gives a periodic exponent word. The affine updates
are invertible modulo a prime from that word, forcing it to divide a later
prime in the strictly increasing chain.
-/

namespace Erdos1052.ForcedCore

private theorem power_interval_upper {i j d v : ℕ} (hlo : v < 2^i*d)
    (hhi : 2^j*d ≤ 2*v) : j ≤ i := by
  by_contra! h
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
  have hm := Nat.mul_le_mul_right d hp
  rw [pow_succ] at hm
  nlinarith

theorem prime_chain_no_bounded_remainders {q e d : ℕ → ℕ} {v : ℕ}
    (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (inc : StrictMono q)
    (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
    (pos : ∀ n, 0 < d n) (lim : ∀ n, d n ≤ v)
    (remStep : ∀ n, d (n+1)+v = 2^(e n)*d n) : False := by
  classical
  have lower (n : ℕ) : v < 2^(e n)*d n := by rw [← remStep]; have := pos (n+1); omega
  have upper (n : ℕ) : 2^(e n)*d n ≤ 2*v := by rw [← remStep]; have := lim (n+1); omega
  have sameExp {n m : ℕ} (h : d n = d m) : e n = e m := by
    apply le_antisymm
    · exact power_interval_upper (lower m) (h ▸ upper n)
    · exact power_interval_upper (lower n) (h.symm ▸ upper m)
  have sameNext {n m : ℕ} (h : d n = d m) : d (n+1) = d (m+1) := by
    have hn := remStep n
    rw [sameExp h, h, ← remStep m] at hn
    omega
  have propagate {n m : ℕ} (h : d n = d m) (t : ℕ) : d (n+t) = d (m+t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact sameNext ih
  obtain ⟨i,j,hij,hij'⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := d) (fun n => Finset.mem_range.mpr (show d n < v+1 by have := lim n; omega))
    (Finset.range (v+1)).finite_toSet
  let T := j-i
  have hT : 0 < T := Nat.sub_pos_of_lt hij
  have hfirst : d i = d (i+T) := by simpa [T,Nat.add_sub_of_le hij.le] using hij'
  have cycles (k : ℕ) : d i = d (i+k*T) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := propagate hfirst (k*T)
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm T (k*T)] using ih.trans h
  let p := q i
  let : Fact (Nat.Prime p) := ⟨pr i⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact ho i ((Nat.prime_dvd_prime_iff_eq (pr i) Nat.prime_two).mp hd)
  have castStep (n : ℕ) : (q (n+1) : ZMod p) + 1 = (2 : ZMod p)^(e n)*(q n : ZMod p) := by
    exact_mod_cast congrArg (fun z : ℕ => (z : ZMod p)) (step n)
  have cancel {n m : ℕ} (h : d n = d m) (t : ℕ) :
      (q (n+t) : ZMod p) = (q (m+t) : ZMod p) → (q n : ZMod p) = (q m : ZMod p) := by
    induction t with
    | zero => exact id
    | succ t ih =>
      intro he
      apply ih
      apply mul_left_cancel₀ (pow_ne_zero (e (m+t)) htwo)
      rw [← sameExp (propagate h t), ← castStep (n+t), sameExp (propagate h t), ← castStep (m+t)]
      exact congrArg (· + 1) he
  let z (k : ℕ) : ZMod p := q (i+k*T)
  obtain ⟨k,l,hkl,hz⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := z)
    (fun _ => Set.mem_univ _) (Set.finite_univ : (Set.univ : Set (ZMod p)).Finite)
  let u := l-k
  have hu : 0<u := Nat.sub_pos_of_lt hkl
  have hl : u+k = l := Nat.sub_add_cancel hkl.le
  have idx : i+u*T+k*T = i+l*T := by rw [Nat.add_assoc, ← Nat.add_mul,hl]
  have hcast := cancel (cycles u) (k*T) (by simpa only [idx,z] using hz)
  have zero : (q (i+u*T) : ZMod p) = 0 := hcast.symm.trans (ZMod.natCast_self p)
  have dvd := (ZMod.natCast_eq_zero_iff _ p).mp zero
  have eq := (Nat.prime_dvd_prime_iff_eq (pr i) (pr (i+u*T))).mp dvd
  have hlt : i < i+u*T := Nat.lt_add_of_pos_right (Nat.mul_pos hu hT)
  exact (inc hlt).ne eq

end Erdos1052.ForcedCore
