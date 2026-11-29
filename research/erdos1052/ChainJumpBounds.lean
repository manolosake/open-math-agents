import research.erdos1052.BinaryPrimeChain

/-!
# Simultaneous jumps in binary chains with a rational product

After normalizing by the accumulated powers of two, each chain has a
positive limit. At independently chosen cutoffs the product of the frontier
values gives an upper approximant with an integer numerator. Its positive
remainder bounds the combined reciprocals of the next frontier values.
The single-chain intervals are from `BinaryPrimeChain`. S. W. Graham's
finite prime-chain method is a precursor to their use for unitary perfection.
-/

namespace Erdos1052.ForcedCore

open Filter Topology

noncomputable def normalizedChainLimit (q e : ℕ → ℕ) : ℝ := ⨅ n, chainUpper q e n

theorem normalized_chain_limit_spec {q e : ℕ → ℕ} (hq : ∀ n, 1 < q n)
    (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
    0 < normalizedChainLimit q e ∧
      Tendsto (chainUpper q e) atTop (𝓝 (normalizedChainLimit q e)) ∧
      ∀ n, chainLower q e n ≤ normalizedChainLimit q e ∧
        normalizedChainLimit q e < chainUpper q e n := by
  obtain ⟨upper,lower⟩ := chain_intervals he step
  have bound (n m : ℕ) (le : n ≤ m) : chainLower q e n ≤ chainUpper q e m :=
    (lower le).trans (chain_lower_le_upper q e m)
  have conv : Tendsto (chainUpper q e) atTop (𝓝 (normalizedChainLimit q e)) :=
    tendsto_atTop_ciInf upper.antitone ⟨chainLower q e 0,fun _ ⟨m,hm⟩ => hm ▸ bound 0 m (Nat.zero_le m)⟩
  have lo (n : ℕ) : chainLower q e n ≤ normalizedChainLimit q e :=
    ge_of_tendsto conv ((eventually_ge_atTop n).mono (fun m hm => bound n m hm))
  have pos : (0:ℝ) < chainLower q e 0 := by
    have one : (1:ℝ) < q 0 := by exact_mod_cast hq 0
    simpa [chainLower,chainScale] using sub_pos.mpr one
  exact ⟨pos.trans_le (lo 0),conv,fun n => ⟨lo n,
    (upper.antitone.le_of_tendsto conv (n+1)).trans_lt (upper (Nat.lt_succ_self n))⟩⟩

private theorem one_sub_sum_le_product (I : Finset ℕ) (x : ℕ → ℝ)
    (h : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ I, x i ≤ ∏ i ∈ I, (1-x i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hI := fun j (hj : j ∈ I) => h j (Finset.mem_insert_of_mem hj)
    have hx := h i (Finset.mem_insert_self i I)
    have hxsum := mul_nonneg hx.1 (Finset.sum_nonneg (fun j hj => (hI j hj).1))
    have mul := mul_le_mul_of_nonneg_left (ih hI) (sub_nonneg.mpr hx.2)
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    nlinarith only [mul,hxsum]

private theorem chain_next_interval {q e : ℕ → ℕ} (hq : ∀ n, 1 < q n)
    (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (n : ℕ) :
    (q n:ℝ) * (1 - 2 / ((2:ℝ)^(e n) * q n)) ≤
      normalizedChainLimit q e * chainScale e n ∧
      normalizedChainLimit q e * chainScale e n < q n := by
  obtain ⟨_,_,bound⟩ := normalized_chain_limit_spec hq he step
  have sc (k : ℕ) : (0:ℝ) < chainScale e k := by exact_mod_cast chainScale_pos e k
  have cq : (0:ℝ) < q n := by exact_mod_cast (Nat.zero_lt_one.trans (hq n))
  have hp : (0:ℝ) < 2^(e n) := by positivity
  have hn := (div_le_iff₀ (sc (n+1))).mp ((bound (n+1)).1)
  have eq : (q (n+1):ℝ)+1 = (2:ℝ)^(e n)*q n := by exact_mod_cast step n
  simp only [chainScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hn
  constructor
  · have simpler : (q n:ℝ) * (1 - 2 / ((2:ℝ)^(e n) * q n)) = q n - 2/(2:ℝ)^(e n) := by
      field_simp
    rw [simpler]
    have gap : (q n:ℝ) - normalizedChainLimit q e * chainScale e n ≤ 2/(2:ℝ)^(e n) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith only [hn,eq]
    linarith
  · exact (lt_div_iff₀ (sc n)).mp ((bound n).2)

/-- At every independent choice of cutoffs, the natural numerator remainder
is positive and at most the total reciprocal contribution from the next jumps. -/
theorem rational_chain_product_remainder (I : Finset ℕ) (nonempty : I.Nonempty)
    (q e : ℕ → ℕ → ℕ) (hq : ∀ i ∈ I, ∀ n, 1 < q i n)
    (he : ∀ i ∈ I, ∀ n, 0 < e i n)
    (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n) (u v : ℕ) (hv : 0<v)
    (ratio : (∏ i ∈ I, normalizedChainLimit (q i) (e i)) = (u:ℝ)/v) (k : ℕ → ℕ) :
    let P := ∏ i ∈ I, q i (k i)
    let S := ∏ i ∈ I, chainScale (e i) (k i)
    u*S < v*P ∧
      ((v*P-u*S:ℕ):ℝ) ≤ (v:ℝ)*P * ∑ i ∈ I, 2/((2:ℝ)^(e i (k i)) * q i (k i)) := by
  classical
  let P := ∏ i ∈ I, q i (k i)
  let S := ∏ i ∈ I, chainScale (e i) (k i)
  let x (i : ℕ) : ℝ := 2/((2:ℝ)^(e i (k i))*q i (k i))
  let y (i : ℕ) : ℝ := normalizedChainLimit (q i) (e i)*chainScale (e i) (k i)
  change u*S < v*P ∧ ((v*P-u*S:ℕ):ℝ) ≤ v*(P:ℝ)*∑ i ∈ I, x i
  have hvr : (0:ℝ)<v := by exact_mod_cast hv
  have F (i : ℕ) (hi : i ∈ I) := chain_next_interval (hq i hi) (he i hi) (step i hi) (k i)
  have qpos (i : ℕ) (hi : i ∈ I) : (1:ℝ)<q i (k i) := by exact_mod_cast hq i hi (k i)
  have yPos (i : ℕ) (hi : i ∈ I) : 0 < y i := by
    apply mul_pos (normalized_chain_limit_spec (hq i hi) (he i hi) (step i hi)).1
    exact_mod_cast chainScale_pos (e i) (k i)
  have hx (i : ℕ) (hi : i ∈ I) : 0 ≤ x i ∧ x i ≤ 1 := by
    have hp : (2:ℝ) ≤ (2:ℝ)^(e i (k i)) := by
      exact_mod_cast (show (2:ℕ) ≤ 2^(e i (k i)) by
        simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e i (k i) from he i hi _))
    have den : (2:ℝ) ≤ 2^(e i (k i))*q i (k i) := by
      simpa using mul_le_mul hp (qpos i hi).le (by norm_num : (0:ℝ)≤1) (by positivity)
    exact ⟨by dsimp [x]; positivity, (div_le_one (by linarith)).mpr den⟩
  have prodY : (∏ i ∈ I, y i) = (u:ℝ)/v*S := by
    simp only [y,Finset.prod_mul_distrib,ratio,S,Nat.cast_prod]
  have prodQ : (∏ i ∈ I, (q i (k i):ℝ)) = P := by simp [P]
  have strict := Finset.prod_lt_prod_of_nonempty yPos (fun i hi => (F i hi).2) nonempty
  rw [prodY,prodQ,div_mul_eq_mul_div] at strict
  have intgap : u*S < v*P := by
    have h := (div_lt_iff₀ hvr).mp strict
    rw [mul_comm (P:ℝ)] at h
    exact_mod_cast h
  have low := Finset.prod_le_prod (fun i hi => mul_nonneg (zero_le_one.trans (qpos i hi).le)
      (sub_nonneg.mpr (hx i hi).2)) (fun i hi => (F i hi).1)
  change (∏ i ∈ I, (q i (k i):ℝ)*(1-x i)) ≤ ∏ i ∈ I, y i at low
  rw [Finset.prod_mul_distrib,prodQ,prodY,div_mul_eq_mul_div] at low
  have lb := (mul_le_mul_of_nonneg_left (one_sub_sum_le_product I x hx) (Nat.cast_nonneg P)).trans low
  have lb' := (le_div_iff₀ hvr).mp lb
  refine ⟨intgap,?_⟩
  rw [Nat.cast_sub intgap.le,Nat.cast_mul,Nat.cast_mul]
  nlinarith only [lb']

/-- At least one jump multiplier is controlled by the product of the other
current frontier values, for every independent choice of positions. -/
theorem rational_chain_product_has_bounded_jump (I : Finset ℕ) (nonempty : I.Nonempty)
    (q e : ℕ → ℕ → ℕ) (hq : ∀ i ∈ I, ∀ n, 1 < q i n)
    (he : ∀ i ∈ I, ∀ n, 0 < e i n)
    (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n) (u v : ℕ) (hv : 0<v)
    (ratio : (∏ i ∈ I, normalizedChainLimit (q i) (e i)) = (u:ℝ)/v) (k : ℕ → ℕ) :
    ∃ i ∈ I, 2^(e i (k i)) ≤ 2*v*I.card*∏ j ∈ I.erase i, q j (k j) := by
  classical
  let P := ∏ i ∈ I, q i (k i)
  let S := ∏ i ∈ I, chainScale (e i) (k i)
  let N := I.card
  have ppos : 0<P := Finset.prod_pos fun i hi => Nat.zero_lt_one.trans (hq i hi _)
  have npos : 0<N := Finset.card_pos.mpr nonempty
  have ⟨strict,cap⟩ := rational_chain_product_remainder I nonempty q e hq he step u v hv ratio k
  change u*S < v*P at strict
  change ((v*P-u*S:ℕ):ℝ) ≤ (v:ℝ)*P * ∑ i ∈ I, 2/((2:ℝ)^(e i (k i))*q i (k i)) at cap
  have one : (1:ℝ) ≤ ((v*P-u*S:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt strict
  have total := one.trans cap
  by_contra! large
  let C : ℝ := (v:ℝ)*P*N
  have cpos : 0<C := by dsimp [C]; positivity
  have lt (i : ℕ) (hi : i ∈ I) : (2:ℝ)/((2:ℝ)^(e i (k i))*q i (k i)) < 1/C := by
    have qi := Nat.zero_lt_one.trans (hq i hi (k i))
    have mult := Nat.mul_lt_mul_of_pos_right (large i hi) qi
    rw [Nat.mul_assoc (2*v*I.card),Finset.prod_erase_mul I (fun j => q j (k j)) hi] at mult
    have den : (0:ℝ)<(2:ℝ)^(e i (k i))*q i (k i) := by positivity
    apply (div_lt_div_iff₀ den cpos).mpr
    have big : (2:ℝ)*v*I.card*(P:ℝ) < (2:ℝ)^(e i (k i))*q i (k i) := by exact_mod_cast mult
    dsimp only [C,N]
    nlinarith only [big]
  have sumlt := Finset.sum_lt_sum_of_nonempty nonempty lt
  simp only [Finset.sum_const,nsmul_eq_mul] at sumlt
  have hp : (0:ℝ)<(v:ℝ)*P := by positivity
  have lhs := mul_lt_mul_of_pos_left sumlt hp
  have id : (v:ℝ)*P*((I.card:ℝ)*(1/C)) = 1 := by
    dsimp [C,N]
    field_simp
  rw [id] at lhs
  exact total.not_gt lhs

end Erdos1052.ForcedCore
