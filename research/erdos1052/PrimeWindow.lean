import research.erdos1052.MersenneProductTail

/-!
# Sharpening a chain bound by inspecting possible prime parents

If an odd prime r divides q+1 for another odd prime q, then q=2jr−1.
The first K such parents can be inspected directly. Every later parent
has charge at most 2(K+1)r/(2(K+1)r−2). A finite table of upper bounds then controls
every chain in the free support.
-/

namespace Erdos1052.ForcedCore

def maxList (base : ℚ) : List ℚ → ℚ
  | [] => base
  | x :: xs => max x (maxList base xs)

private theorem maxList_base (b : ℚ) (xs : List ℚ) : b ≤ maxList b xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact ih.trans (le_max_right ..)

private theorem le_maxList_of_mem {x b : ℚ} {xs : List ℚ} (h : x ∈ xs) :
    x ≤ maxList b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

def primeParent (r i : ℕ) : ℕ := 2*(i+1)*r-1

def parentTail (K r : ℕ) : ℚ :=
  let n := (2*((K:ℚ)+1)*r)
  n/(n-2)

def windowValue (permitted : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ) (r : ℕ) : ℚ :=
  maxList (parentTail K r) ((List.range K).map fun i =>
    let q := primeParent r i
    if permitted q then abundance q * w q else 1)

theorem charge_le_at_floor {q r : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hqr : 2*r ≤ 1+q) : abundance q*potential q ≤ potential r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have hqr' : 2*(r:ℚ)≤1+q := by exact_mod_cast hqr
  simp only [abundance, potential, if_pos hq, if_pos hr]
  have hz : (q:ℚ)≠0 := by linarith
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem parent_form {q r : ℕ} (pq : q.Prime) (hq : q ≠ 2) (pr : r.Prime)
    (hr : r ≠ 2) (hd : r ∣ 1+q) : ∃ t : ℕ, 0 < t ∧ 1+q = 2*t*r := by
  obtain ⟨u,hu⟩ := pq.odd_of_ne_two hq
  have he : 2 ∣ 1+q := ⟨u+1, by omega⟩
  obtain ⟨k,hk⟩ := hd
  rw [hk] at he
  have hnr : ¬ 2 ∣ r := fun h => hr ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp h).symm
  obtain ⟨t,ht⟩ := (Nat.prime_two.dvd_mul.mp he).resolve_left hnr
  refine ⟨t, ?_, by rw [hk, ht]; ring⟩
  by_contra! ht0
  simp [show t=0 by omega] at ht
  simp [ht] at hk

private theorem tail_dominates {q r K : ℕ} (hq : 2<q) (hr : 2<r)
    (h : 2*(K+1)*r ≤ 1+q) : abundance q*potential q ≤ parentTail K r := by
  have hq' : (2:ℚ)<q := by exact_mod_cast hq
  have hr' : (2:ℚ)<r := by exact_mod_cast hr
  have he : 2*((K:ℚ)+1)*r ≤ 1+q := by exact_mod_cast h
  have hk : 0 ≤ (K:ℚ)*r := by positivity
  have hz : (q:ℚ)≠0 := by linarith
  have id : abundance q*potential q = ((q:ℚ)+1)/((q:ℚ)-1) := by
    simp only [abundance, potential, if_pos hq]
    field_simp
  rw [id, parentTail]
  apply (div_le_div_iff₀ (by linarith) (by nlinarith)).mpr
  nlinarith

theorem parent_window_bound (P : ℕ → Bool) (K : ℕ) (w : ℕ → ℚ)
    (hle : ∀ n, w n ≤ potential n) {q r : ℕ}
    (pq : q.Prime) (oq : q ≠ 2) (pr : r.Prime) (orr : r ≠ 2)
    (hd : r ∣ 1+q) (hp : P q = true) : abundance q*w q ≤ windowValue P K w r := by
  have q2 : 2 < q := by have h := pq.two_le; omega
  have r2 : 2 < r := by have h := pr.two_le; omega
  obtain ⟨t,ht,he⟩ := parent_form pq oq pr orr hd
  by_cases h : t ≤ K
  · have hi : t-1 < K := by omega
    have he' : primeParent r (t-1) = q := by
      rw [primeParent, show t-1+1=t by omega]
      omega
    apply le_maxList_of_mem
    apply List.mem_map.mpr
    refine ⟨t-1, List.mem_range.mpr hi, ?_⟩
    simp only [he', hp, if_true]
  · apply (mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)).trans
    apply (tail_dominates q2 r2 (K := K) ?_).trans (maxList_base ..)
    rw [he]
    exact Nat.mul_le_mul_right r (by omega)

/-- A computable upper bound using a finite set of permitted small terminals
and a finite search for prime parents. All bounds are uniform in the exponent. -/
theorem weighted_terminal_bound (w : ℕ → ℚ) (hw : ∀ q, 1 ≤ w q)
    (hle : ∀ q, w q ≤ potential q) {T A : Finset ℕ} {a C : ℕ}
    (hc : C ≠ 0) (hp : ∀ q ∈ T, Nat.Prime q ∧ q ≠ 2)
    (child : ∀ q ∈ T, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1+q → abundance q*w q ≤ w r)
    (hd : shifts T ∣ 2^a*C*supportProd T) (ha : ∀ q ∈ A, 2 ≤ q)
    (cover : ∀ q ∈ T, q ∈ smallMersennes → q ∈ A) :
    (∏ q ∈ T, abundance q) ≤ primeWeightProduct w C *
      ((256/255 : ℚ)*∏ q ∈ A, (abundance q*w q)) := by
  classical
  have h2w : w 2 = 1 := le_antisymm (hle 2) (hw 2)
  have hn (q : ℕ) (hq : q ∈ T) (hnt : ¬∃ k : ℕ, 1+q=2^k) :
      abundance q*w q ≤ primeWeightProduct w (1+q) := by
    obtain ⟨r,pr,orr,hr⟩ := odd_factor_of_shift hnt
    have h := child q hq r pr orr hr
    exact (h.trans_eq (primeWeightProduct.prime w pr).symm).trans
      (primeWeightProduct.mono_dvd w hw (by omega) hr)
  have hres := weighted_residual_majorant w hw h2w hc hp hd hn
  apply hres.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (primeWeightProduct.ge_one w hw C))
  let L := terminalSet T
  let B := L ∩ smallMersennes
  have hBL : B ⊆ L := Finset.inter_subset_left
  have sub : B ⊆ A := fun q h => cover q (mem_terminalSet.mp (Finset.mem_inter.mp h).1).1
    (Finset.mem_inter.mp h).2
  have pos (q : ℕ) : 0 ≤ abundance q*w q :=
    mul_nonneg (by unfold abundance; positivity) (zero_le_one.trans (hw q))
  have one (q : ℕ) (hq : q ∈ A) : 1 ≤ abundance q*w q := by
    apply one_le_mul_of_one_le_of_one_le _ (hw q)
    have hq' : (2:ℚ) ≤ q := by exact_mod_cast ha q hq
    unfold abundance
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hs : (∏ q ∈ B, (abundance q*w q)) ≤ ∏ q ∈ A, (abundance q*w q) :=
    Finset.prod_le_prod_of_subset_of_one_le sub (fun q _ => pos q) (fun q hq _ => one q hq)
  have ht (q : ℕ) (h : q ∈ L \ B) := (mem_terminalSet.mp (Finset.mem_sdiff.mp h).1).1
  have hb : (∏ q ∈ L \ B, (abundance q*w q)) ≤ ∏ q ∈ L \ B, terminalFactor q := by
    apply Finset.prod_le_prod (fun q _ => pos q)
    intro q hq
    have pq := hp q (ht q hq)
    have q2 : 2 < q := by have hk := pq.1.two_le; have ho := pq.2; omega
    rw [← charge_eq q2]
    exact mul_le_mul_of_nonneg_left (hle q) (by unfold abundance; positivity)
  have hb' := large_terminal_product (L \ B) (fun q h => (hp q (ht q h)).1)
    (fun _ h => (mem_terminalSet.mp (Finset.mem_sdiff.mp h).1).2)
    (fun _ h hm => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,hm⟩))
  change (∏ q ∈ L, (abundance q*w q)) ≤ _
  rw [← Finset.prod_sdiff (f := fun q => abundance q*w q) hBL]
  exact mul_le_mul (hb.trans hb') hs (Finset.prod_nonneg (fun q _ => pos q)) (by norm_num)

end Erdos1052.ForcedCore
