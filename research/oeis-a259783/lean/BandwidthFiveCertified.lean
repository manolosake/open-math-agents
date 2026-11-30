import BandwidthPadeLift
import BandwidthFiveWitness
import BandwidthField

namespace BandwidthFiveCertified
open BandwidthDigits BandwidthFiveWitness Polynomial BandwidthField

noncomputable abbrev F (n x : ℕ) := decode b n x

private lemma bound_eq (n : ℕ) : bound n=b^n := by
  simp only [bound,b,Nat.shiftLeft_eq,one_mul,pow_mul]

private lemma general_coeff (base n L x c i : ℕ) (e : base=2^24) (hc : c<base)
    (h : x &&& (c*((base^L-1)/(base-1))) = x) : (decode base n x).coeff i≤c := by
  subst base
  exact decode_small (fun k => masked_digit 24 L x c k (by decide) hc h) i

private lemma bounded_coeff {n x c : ℕ} (hc : c < b) (h : x &&& mask c = x) (i : ℕ) :
    (F n x).coeff i≤c := by
  rw [mask,bound_eq] at h
  exact general_coeff b n len x c i (by decide) hc h

private lemma value {n x : ℕ} (h : x<bound n) : (F n x).eval b=x := by
  rw [eval_decode,Nat.mod_eq_of_lt (bound_eq n ▸ h)]

private lemma digit_shift (x k : ℕ) : digit b x k = (x >>> (24*k)) % b := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,show b=2^24 by decide,pow_mul]

noncomputable abbrev S := F len sn
noncomputable abbrev P := F 92871 pn
noncomputable abbrev Q := F 92891 qn
noncomputable abbrev U := F 92890 un
noncomputable abbrev V := F 92870 vn
noncomputable abbrev W := F len prodQuot
noncomputable abbrev Z := F len bezQuot

theorem data :
    (reduce P).natDegree < 92890 ∧ (reduce Q).natDegree = 92890 ∧
    IsCoprime (reduce P) (reduce Q) ∧
    X^(92890+92890) ∣ reduce S*reduce Q-reduce P := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨ls,lp,lq,lu,lv,lw,lz,top⟩ := lengths
  obtain ⟨ms,mp,mq,mu,mv⟩ := small
  obtain ⟨mw,mz,prod,bez⟩ := quotients
  have bpos : 0 < b := by decide
  have b7 : 7<b := by decide
  have bw : 1048575<b := by decide
  have ds : ∀ i, S.coeff i ≤ 7 := bounded_coeff b7 ms
  have dp : ∀ i, P.coeff i ≤ 7 := bounded_coeff b7 mp
  have dq : ∀ i, Q.coeff i ≤ 7 := bounded_coeff b7 mq
  have du : ∀ i, U.coeff i ≤ 7 := bounded_coeff b7 mu
  have dv : ∀ i, V.coeff i ≤ 7 := bounded_coeff b7 mv
  have dw : ∀ i, W.coeff i ≤ 1048575 := bounded_coeff bw mw
  have dz : ∀ i, Z.coeff i ≤ 1048575 := bounded_coeff bw mz
  have dpLen : P.natDegree<92871 := ofFn_natDegree_lt (by decide : 1≤92871) _
  have dqLen : Q.natDegree<92891 := ofFn_natDegree_lt (by decide : 1≤92891) _
  have duLen : U.natDegree<92890 := ofFn_natDegree_lt (by decide : 1≤92890) _
  have dvLen : V.natDegree<92870 := ofFn_natDegree_lt (by decide : 1≤92870) _
  refine ⟨(natDegree_map_le ..).trans_lt (dpLen.trans (by decide)),?_,?_,?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_map_le ..).trans (by omega))
    rw [coeff_map,show Q.coeff 92890 = digit b qn 92890 from
      ofFn_coeff_eq_val_of_lt (fun j : Fin 92891 => digit b qn j.val) (by decide)]
    have one : digit b qn 92890 = 1 := (digit_shift qn 92890).trans top
    rw [one]
    decide
  · apply BandwidthField.bezout bpos U V P Q Z
    · intro k
      rw [coeff_add]
      have a := product_bound U P duLen du dp k
      have h := product_bound V Q dvLen dv dq k
      change _ < 16777216
      omega
    · intro k
      have e : (1:ℕ[X]).coeff k≤1 := by simp [coeff_one]; split <;> decide
      have z := dz k
      change _ < 16777216
      omega
    · rw [value lu,value lp,value lv,value lq,value lz]
      exact bez
  · apply BandwidthField.truncated (b:=b) (L:=len) bpos (by decide) S Q P W
    · intro k
      rw [mul_comm]
      exact (product_bound Q S dqLen dq ds k).trans_lt (by decide)
    · intro k
      have a := dw k
      have h := dp k
      change _ < 16777216
      omega
    · rw [value ls,value lq,value lw,value lp,←bound_eq]
      exact prod

private theorem apply_certificate (d : ℕ) (hd : 0<d) (seq : ℕ → ℕ)
    (T A B : (ZMod 5)[X])
    (observed : ∀ i, i<d+d → T.coeff i = seq i)
    (h : A.natDegree<d ∧ B.natDegree=d ∧ IsCoprime A B ∧ X^(d+d) ∣ T*B-A) :
    ∀ r, r<d → ∀ v : Fin r → ℚ, ∃ n<d, (seq (n+1+r):ℚ) ≠
      ∑ j : Fin r, v j*(seq (n+1+j.val):ℚ) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact BandwidthPade.from_prefix (d:=d) (p:=5) hd seq T A B observed h.1 h.2.1 h.2.2.1 h.2.2.2

/-- Actual permutation counts enter only through their finite observed prefix. -/
theorem obstruction (sequence : ℕ → ℕ)
    (observed : ∀ i, i<92890+92890 → (reduce S).coeff i = sequence i) :
    ∀ r, r<92890 → ∀ v : Fin r → ℚ, ∃ n<92890, (sequence (n+1+r) : ℚ) ≠
      ∑ j : Fin r, v j*(sequence (n+1+j.val):ℚ) := by
  exact apply_certificate 92890 (by decide) sequence (reduce S) (reduce P) (reduce Q) observed data

end BandwidthFiveCertified
