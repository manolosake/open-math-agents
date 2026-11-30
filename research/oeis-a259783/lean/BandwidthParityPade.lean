import BandwidthParityMatrix
import BandwidthPadeLift

/-! # Exact binary Padé witness for the 88-dimensional parity obstruction -/

namespace BandwidthParity.Pade
open Polynomial Finset

def lane (m a k : ℕ) : F := if k < m ∧ a.testBit k=true then 1 else 0

noncomputable def packed (m a : ℕ) : F[X] := ofFn m fun j : Fin m => lane m a j.val

theorem at_lane (m a k : ℕ) : (packed m a).coeff k = lane m a k := by
  by_cases h : k < m
  · exact ofFn_coeff_eq_val_of_lt (fun j : Fin m => lane m a j.val) h
  · unfold packed
    rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt h)]
    simp [lane,h]

def conv (m a n b k : ℕ) : F :=
  ∑ j ∈ range (k+1), lane m a j * lane n b (k-j)

theorem conv_coeff (m a n b k : ℕ) :
    (packed m a * packed n b).coeff k = conv m a n b k := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [at_lane,conv]

def s : ℕ := 1901415510427776076628483837584557173783946297689429
def p : ℕ := 393457268418094908757
def q : ℕ := 309485083608338955753226241
def u : ℕ := 19740968791124084944557392
def v : ℕ := 24289060703438180625

noncomputable abbrev S := packed 176 s
noncomputable abbrev P := packed 69 p
noncomputable abbrev Q := packed 89 q
noncomputable abbrev U := packed 85 u
noncomputable abbrev V := packed 65 v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem products : (∀ k : Fin 176, conv 176 s 89 q k.val = lane 69 p k.val) ∧
    (∀ k : Fin 160, conv 85 u 69 p k.val + conv 65 v 89 q k.val =
      if k.val=0 then 1 else 0) := by decide +kernel

theorem bound {m : ℕ} (hm : 1 ≤ m) (a : ℕ) : (packed m a).natDegree < m :=
  ofFn_natDegree_lt hm _

theorem degrees : P.natDegree<88 ∧ Q.natDegree=88 := by
  have hp  : P.natDegree < 69 := bound (m:=69) (by decide) p
  have hq  : Q.natDegree < 89 := bound (m:=89) (by decide) q
  refine ⟨hp.trans (by decide),natDegree_eq_of_le_of_coeff_ne_zero (by omega) ?_⟩
  rw [at_lane]
  decide

theorem coprime : IsCoprime P Q := by
  refine ⟨U,V,?_⟩
  have small : (U*P+V*Q).natDegree < 160 := by
    have p0  : P.natDegree < 69 := bound (m:=69) (by decide) p
    have q0  : Q.natDegree < 89 := bound (m:=89) (by decide) q
    have u0  : U.natDegree < 85 := bound (m:=85) (by decide) u
    have v0  : V.natDegree < 65 := bound (m:=65) (by decide) v
    apply (natDegree_add_le ..).trans_lt
    apply max_lt
    · exact (natDegree_mul_le ..).trans_lt (by omega)
    · exact (natDegree_mul_le ..).trans_lt (by omega)
  ext k
  by_cases h : k<160
  · rw [coeff_add,conv_coeff,conv_coeff,coeff_one]
    simpa [eq_comm] using products.2 ⟨k,h⟩
  · rw [coeff_eq_zero_of_natDegree_lt (small.trans_le (Nat.le_of_not_gt h)),coeff_one]
    simp [show k≠0 by omega]

theorem truncated : X^(88+88) ∣ S*Q-P := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,sub_eq_zero,conv_coeff,at_lane]
  exact products.1 ⟨k,hk⟩

set_option maxRecDepth 4000 in
theorem nonzero_hankel : (Matrix.of (fun i j : Fin 88 => S.coeff (i.val+1+j.val))).det ≠ 0 :=
  BandwidthPade.hankel (by decide) _ P Q degrees.1 degrees.2 coprime truncated

end BandwidthParity.Pade
