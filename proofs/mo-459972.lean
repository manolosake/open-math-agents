import OMAStatements.S_mo_459972

/-!
We use two weighted cyclic shifts on a finite square over the 2-adic integers.
For a step from s to t its weight is 2^(1+h(s)-h(t)), where h is the
minimum of the two coordinates. The exponent is nonnegative and telescopes
around each square. Each vertex has an incoming exponent at most one,
whereas the two edges leaving (n,n) both have exponent n+1.
-/

namespace DVRGrid

private abbrev Side (n : ℕ) := Fin (n + 1)
private abbrev Grid (n : ℕ) := Side n × Side n

private def prev {n : ℕ} (i : Side n) : Side n :=
  if i.val = 0 then Fin.last n else ⟨i.val - 1, by omega⟩

private def nextIx {n : ℕ} (i : Side n) : Side n :=
  if h : i.val = n then ⟨0, Nat.zero_lt_succ _⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩

private def back (n : ℕ) : Side n ≃ Side n where
  toFun := prev
  invFun := nextIx
  left_inv i := by
    rcases i with ⟨v,hv⟩
    apply Fin.ext
    by_cases h : v = 0
    · subst v
      simp [prev, nextIx]
    · have hn : v - 1 ≠ n := by omega
      simp [prev, nextIx, h, hn, Nat.sub_add_cancel (show 1 ≤ v by omega)]
  right_inv i := by
    rcases i with ⟨v,hv⟩
    apply Fin.ext
    by_cases h : v = n
    · subst v
      simp [prev, nextIx]
    · simp [prev, nextIx, h]

private def bx (n : ℕ) : Grid n ≃ Grid n := (back n).prodCongr (Equiv.refl _)
private def byy (n : ℕ) : Grid n ≃ Grid n := (Equiv.refl _).prodCongr (back n)

private def height {n : ℕ} (v : Grid n) : ℕ := min v.1.val v.2.val

private theorem prev_bound {n : ℕ} (i : Side n) : i.val ≤ (prev i).val + 1 := by
  unfold prev
  split <;> simp_all
  omega

private theorem xbound {n : ℕ} (v : Grid n) :
    height v ≤ 1 + height (bx n v) := by
  change min v.1.val v.2.val ≤ 1 + min (prev v.1).val v.2.val
  have := prev_bound v.1
  omega

private theorem ybound {n : ℕ} (v : Grid n) :
    height v ≤ 1 + height (byy n v) := by
  change min v.1.val v.2.val ≤ 1 + min v.1.val (prev v.2).val
  have := prev_bound v.2
  omega

private def wt {n : ℕ} (b : Grid n ≃ Grid n) (v : Grid n) : ℕ :=
  1 + height (b v) - height v

private theorem xsmall {n : ℕ} (v : Grid n) (hv : v.1.val ≠ 0) :
    wt (bx n) v ≤ 1 := by
  change 1 + min (prev v.1).val v.2.val - min v.1.val v.2.val ≤ 1
  simp only [prev, if_neg hv]
  omega

private theorem ysmall {n : ℕ} (v : Grid n) (hv : v.1.val = 0) :
    wt (byy n) v ≤ 1 := by
  change 1 + min v.1.val (prev v.2).val - min v.1.val v.2.val ≤ 1
  simp [hv]

private def mat {ι R : Type} [DecidableEq ι] [MonoidWithZero R] (p : R)
    (b : ι ≃ ι) (e : ι → ℕ) : Matrix ι ι R :=
  fun i j => if j = b i then p ^ e i else 0

private theorem mat_mul {ι R : Type} [Fintype ι] [DecidableEq ι] [Semiring R]
    (p : R) (b c : ι ≃ ι) (e g : ι → ℕ) (i j : ι) :
    (mat p b e * mat p c g) i j =
      if j = c (b i) then p ^ (e i + g (b i)) else 0 := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (b i)]
  · simp [mat, mul_ite, pow_add]
  · intro k _ hk
    simp [mat, hk]
  · simp

private theorem mat_vec {ι R : Type} [Fintype ι] [DecidableEq ι] [Semiring R]
    (p : R) (b : ι ≃ ι) (e : ι → ℕ) (v : ι → R) (i : ι) :
    (mat p b e).mulVec v i = p ^ e i * v (b i) := by
  classical
  simp [Matrix.mulVec, dotProduct, mat, ite_mul]

private theorem trans_vec {ι R : Type} [Fintype ι] [DecidableEq ι] [Semiring R]
    (p : R) (b : ι ≃ ι) (e : ι → ℕ) (v : ι → R) (i : ι) :
    (mat p b e).transpose.mulVec v i = p ^ e (b.symm i) * v (b.symm i) := by
  classical
  have he (j : ι) : i = b j ↔ j = b.symm i := by rw [b.eq_symm_apply, eq_comm]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mat, he, ite_mul]

private theorem commute_grid {R : Type} [CommRing R] (p : R) (n : ℕ) :
    Commute (mat p (bx n) (wt (bx n))) (mat p (byy n) (wt (byy n))) := by
  change _ * _ = _ * _
  ext i j
  rw [mat_mul, mat_mul]
  have square : byy n (bx n i) = bx n (byy n i) := rfl
  have total : wt (bx n) i + wt (byy n) (bx n i) =
      wt (byy n) i + wt (bx n) (byy n i) := by
    have h1 := xbound i
    have h2 := ybound i
    have h3 := xbound (byy n i)
    have h4 := ybound (bx n i)
    unfold wt
    rw [square] at h4 ⊢
    omega
  rw [square, total]

/-- Choose an incoming edge separately in each row. -/
private theorem span_grid {R : Type} [CommRing R] (p : R) (n : ℕ) (v : Grid n → R) :
    ∃ a b : Grid n → R, p ^ 1 • v =
      (mat p (bx n) (wt (bx n))).mulVec a + (mat p (byy n) (wt (byy n))).mulVec b := by
  let A (i : Grid n) := if i.1.val = 0 then 0 else p ^ (1 - wt (bx n) i) * v i
  let B (i : Grid n) := if i.1.val = 0 then p ^ (1 - wt (byy n) i) * v i else 0
  refine ⟨A ∘ (bx n).symm, B ∘ (byy n).symm, ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mat_vec, Function.comp_apply,
    Equiv.symm_apply_apply, A, B]
  by_cases h : i.1.val = 0
  · have hpow : wt (byy n) i + (1 - wt (byy n) i) = 1 := by have := ysmall i h; omega
    simp [h, ← mul_assoc, ← pow_add, hpow]
  · have hpow : wt (bx n) i + (1 - wt (bx n) i) = 1 := by have := xsmall i h; omega
    simp [h, ← mul_assoc, ← pow_add, hpow]

private def peak (n : ℕ) : Grid n := (Fin.last n, Fin.last n)

private theorem xpeak (n : ℕ) :
    wt (bx n) ((bx n).symm (peak n)) = n + 1 := by
  unfold wt
  rw [Equiv.apply_symm_apply]
  change 1 + min n n - min (nextIx (Fin.last n)).val n = n + 1
  simp [nextIx, Nat.add_comm]

private theorem ypeak (n : ℕ) :
    wt (byy n) ((byy n).symm (peak n)) = n + 1 := by
  unfold wt
  rw [Equiv.apply_symm_apply]
  change 1 + min n n - min n (nextIx (Fin.last n)).val = n + 1
  simp [nextIx, Nat.add_comm]

end DVRGrid

open DVRGrid in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459972.main) := by
  intro claim
  let p : ℤ_[2] := 2
  have hp : Irreducible p := PadicInt.irreducible_p
  obtain ⟨f, h⟩ := claim ℤ_[2] p hp
  let n := f 1
  let X := mat p (bx n) (wt (bx n))
  let Y := mat p (byy n) (wt (byy n))
  obtain ⟨a, b, eq⟩ := h 1 (Grid n) X Y (commute_grid p n) (span_grid p n) (fun _ => 1)
  have val := congrFun eq (peak n)
  change p ^ n * 1 = X.transpose.mulVec a (peak n) + Y.transpose.mulVec b (peak n) at val
  simp only [X, Y, trans_vec, xpeak, ypeak, mul_one, pow_succ] at val
  have cancel : p ^ n * 1 = p ^ n *
      (p * (a ((bx n).symm (peak n)) + b ((byy n).symm (peak n)))) := by
    simpa only [mul_one, mul_add, mul_assoc] using val
  have inv := mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) cancel
  exact hp.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, inv.symm⟩)
