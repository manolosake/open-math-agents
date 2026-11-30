import Mathlib

namespace BandwidthRestart

/-- A scalar recurrence with nonzero constant coefficient propagates a zero tail backwards. -/
theorem zero_tail {d : ℕ} (hd : 0 < d) {c : Fin d → ℚ} (hc : c ⟨0,hd⟩ ≠ 0)
    (e : ℕ → ℚ) (law : ∀ n, e (n+d)=∑ i : Fin d, c i*e (n+i.val))
    (N : ℕ) (hN : ∀ n, N≤n → e n=0) : ∀ n, e n=0 := by
  have back (n : ℕ) (vanishes : ∀ m, n < m → e m=0) : e n=0 := by
    let z : Fin d := ⟨0,hd⟩
    have only : (∑ i : Fin d,c i*e (n+i.val))=c z*e n := by
      rw [Finset.sum_eq_single z]
      · rfl
      · intro i _ hi
        have h : 0 < i.val := by
          by_contra! hi'
          exact hi (Fin.ext (by change i.val=0; omega))
        simp [vanishes (n+i.val) (by omega)]
      · simp
    have he := law n
    rw [vanishes _ (by omega),only] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  have drain (k : ℕ) : ∀ n, N≤n+k → e n=0 := by
    induction k with
    | zero => simpa using hN
    | succ k ih => intro n hn; exact back n (fun m h => ih m (by omega))
  intro n
  exact drain N n (by omega)

/-- Any eventual linear relation restarts at zero for a sequence obeying a reversible recurrence. -/
theorem restart {d : ℕ} (hd : 0 < d) (s : ℕ → ℚ) (c : Fin d → ℚ) (hc : c ⟨0,hd⟩ ≠ 0)
    (law : ∀ n, s (n+d)=∑ i : Fin d, c i*s (n+i.val)) (r N : ℕ) (t : Fin r → ℚ)
    (h : ∀ n, N≤n → s (n+r)=∑ j : Fin r, t j*s (n+j.val)) :
    ∀ n, s (n+r)=∑ j : Fin r, t j*s (n+j.val) := by
  let e := fun n => s (n+r)-∑ j : Fin r,t j*s (n+j.val)
  have residual_law (n : ℕ) : e (n+d)=∑ i : Fin d,c i*e (n+i.val) := by
    have shift (j : ℕ) : s (n+d+j)=∑ i : Fin d,c i*s (n+i.val+j) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using law (n+j)
    change s (n+d+r) - ∑ j : Fin r,t j*s (n+d+j.val)=_
    simp_rw [shift]
    simp only [e,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  intro n
  exact sub_eq_zero.mp (zero_tail hd hc e residual_law N (fun n hn => sub_eq_zero.mpr (h n hn)) n)

end BandwidthRestart
