import research.erdos1052.RaySeparatedStates
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1

/-!
# Exterior primes of rays with at most two eventual multipliers

The rational remainder construction adapts futurum-dev's prefix limit argument
in open-math-agents PR 59244, using their component limit (PR 52532) and
their merged exterior tuple and balance lemmas (PR 52476). Keeping the
integer remainders as states rules out two arbitrary eventual multipliers
when the exterior support stays bounded.
-/

namespace Erdos1052.ForcedCore

open Finset Filter Topology
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R1 (exterior_tuple balance_weight)

private theorem ray_component_limit (l : Ultrafilter ℕ) (x : ℕ → ℕ) : ∃ w : ℚ,
    (∀ᶠ i in l, w ≤ 1+1/(x i:ℚ)) ∧ Tendsto (fun i => 1+1/(x i:ℚ)) l (𝓝 w) := by
  classical
  by_cases small : ∃ a : ℕ, ∀ᶠ i in l, x i=a
  · obtain ⟨a,ha⟩ := small
    have he : (fun i => 1+1/(x i:ℚ)) =ᶠ[l] (fun _ => 1+1/(a:ℚ)) := ha.mono (fun i h => by simp [h])
    exact ⟨_,he.mono (fun _ h => h.ge),tendsto_const_nhds.congr' he.symm⟩
  · have top : Tendsto x l atTop := by
      apply tendsto_atTop.mpr
      intro K
      have ev : ∀ᶠ i in l, ∀ j ∈ range K, x i ≠ j :=
        (Filter.eventually_all_finset _).mpr (fun j _ => l.eventually_not.mpr (fun h => small ⟨j,h⟩))
      exact ev.mono fun i hi => by by_contra! lt; exact hi _ (mem_range.mpr lt) rfl
    refine ⟨1,Eventually.of_forall (fun i => le_add_of_nonneg_right (by positivity)),?_⟩
    simpa using (tendsto_const_nhds (x := (1:ℚ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp top)

private theorem states_of_balanced_tuples (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (pos : ∀ i, 0 < f i) (edge : ∀ i, f (i+1)+1=m i*f i)
    (all : ∀ J : ℕ, ∃ k ≥ J, ∃ x : Fin B → ℕ,
      (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ))) = 2) :
    ∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1) := by
  classical
  choose k grows x eq using all
  let M (i : ℕ) := ∏ j ∈ range i, m j
  have step (i : ℕ) : 2 ≤ m i := by
    have h := edge i
    have rise := inc (Nat.lt_succ_self i)
    by_contra! small
    have le := Nat.mul_le_mul_right (f i) (show m i ≤ 1 by omega)
    rw [one_mul] at le
    have v : f (i+1)+1 ≤ f i := h.le.trans le
    exact (not_lt_of_ge v) ((show f i < f (i+1) from rise).trans (Nat.lt_succ_self _))
  have mp (i : ℕ) : 0 < M i := prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 2) (step j)
  have ms (i : ℕ) : M (i+1)=M i*m i := prod_range_succ ..
  have ft (i : ℕ) : (0:ℚ)<f i := by exact_mod_cast pos i
  have E (i : ℕ) : (f (i+1):ℚ)+1=(m i:ℚ)*f i := by exact_mod_cast edge i
  have tel (j : ℕ) : (∏ i ∈ range (j+1), (1+1/(f i:ℚ))) * f j = (f 0+1:ℚ)*M j := by
    induction j with
    | zero => simp [M]; field_simp [(ft 0).ne']
    | succ j ih =>
      rw [prod_range_succ,ms,Nat.cast_mul]
      have h : (1+1/(f (j+1):ℚ))*f (j+1)=(m j:ℚ)*f j := by
        rw [←E]; field_simp [(ft _).ne']
      rw [mul_assoc,h]
      linear_combination (m j:ℚ)*ih
  let l := hyperfilter ℕ
  let w (j : ℕ) : ℚ := ∏ b, (1+1/(x j b:ℚ))
  choose c _ conv using fun b : Fin B => ray_component_limit l (fun j => x j b)
  let A : ℚ := (f 0+1:ℚ)*(∏ b, c b)/2
  let a (j : ℕ) : ℚ := (f (k j):ℚ)/(M (k j))
  have ae (j : ℕ) : a j=(f 0+1:ℚ)*w j/2 := by
    have nm : (M (k j):ℚ) ≠ 0 := by exact_mod_cast (mp _).ne'
    apply (div_eq_iff nm).mpr
    have h := tel (k j)
    have ee : w j * (∏ i ∈ range (k j+1), (1+1/(f i:ℚ)))=2 := eq j
    linear_combination w j/2*h - (f (k j):ℚ)/2*ee
  have limw : Tendsto w l (𝓝 (∏ b, c b)) := tendsto_finsetProd _ (fun b _ => conv b)
  have lima : Tendsto a l (𝓝 A) := ((tendsto_const_nhds.mul limw).div_const 2).congr (fun j => (ae j).symm)
  let y (i : ℕ) (v : ℚ) := (f i:ℚ) - M i*v
  have carry (i : ℕ) (v : ℚ) : (m i:ℚ)*y i v=1+y (i+1) v := by
    dsimp [y]; rw [ms,Nat.cast_mul]; linear_combination -(E i)
  have finite (i j : ℕ) (hj : i ≤ k j) : 0 ≤ y i (a j) ∧ y i (a j) ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have z : y (k j) (a j)=0 := by
        dsimp [y,a]
        field_simp [(show (M (k j):ℚ) ≠ 0 by exact_mod_cast (mp _).ne')]
        ring
      simp [z]
    | of_succ i h ih =>
      have e := carry i (a j)
      have two : (2:ℚ) ≤ m i := by exact_mod_cast step i
      refine ⟨?_,?_⟩
      · by_contra! neg
        have := mul_neg_of_pos_of_neg (show (0:ℚ) < m i by linarith) neg
        linarith [ih.1]
      · by_contra! high
        have := mul_lt_mul_of_pos_left high (show (0:ℚ) < m i by linarith)
        linarith [ih.2]
  have bounds (i : ℕ) : 0 ≤ y i A ∧ y i A ≤ 1 := by
    have late : ∀ᶠ j in l, i ≤ j := Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
    have ev : ∀ᶠ j in l, i ≤ k j := late.mono (fun j hj => hj.trans (grows j))
    have lim : Tendsto (fun j => y i (a j)) l (𝓝 (y i A)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul lima)
    exact ⟨ge_of_tendsto lim (ev.mono fun j h => (finite i j h).1),
      le_of_tendsto lim (ev.mono fun j h => (finite i j h).2)⟩
  have den : (0:ℚ) < A.den := by exact_mod_cast A.den_pos
  have scaled (i : ℕ) : (A.den:ℚ)*y i A =
      (((A.den:ℤ)*(f i:ℤ) - (M i:ℤ)*A.num : ℤ):ℚ) := by
    have rat : (A.num:ℚ)=A*(A.den:ℚ) := (div_eq_iff den.ne').mp A.num_div_den
    push_cast
    dsimp [y]
    rw [rat]
    ring
  let t (i : ℕ) : ℤ := (A.den:ℤ)*(f i:ℤ) - (M i:ℤ)*A.num
  have scale (i : ℕ) : (A.den:ℚ)*y i A = (t i:ℚ) := scaled i
  refine ⟨(A.den:ℤ),t,?_,?_⟩
  · intro i
    have positive : 0 < y i A := by
      have e := carry i A
      by_contra! neg
      have prod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m i) (α:=ℚ)) neg
      linarith only [e,prod,(bounds (i+1)).1]
    have below := mul_pos den positive
    have above := mul_le_mul_of_nonneg_left (bounds i).2 den.le
    rw [scale] at below above
    rw [mul_one] at above
    exact ⟨by exact_mod_cast below,by exact_mod_cast above⟩
  · intro i
    have next : (m i:ℚ)*(t i:ℚ) = (A.den:ℚ)+(t (i+1):ℚ) := by
      rw [←scale,←scale]
      linear_combination (A.den:ℚ)*carry i A
    exact_mod_cast next

theorem ray_integer_states_or_many_exterior (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (prime : ∀ i, (f i).Prime) (edge : ∀ i, f (i+1)+1=m i*f i) :
    (∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1)) ∨
    (∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card) := by
  classical
  by_cases can : ∀ J : ℕ, ∃ k ≥ J, ∃ x : Fin B → ℕ,
    (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ))) = 2
  · exact Or.inl (states_of_balanced_tuples B f m inc (fun i => (prime i).pos) edge can)
  push Not at can
  obtain ⟨K,cap⟩ := can
  apply Or.inr
  refine ⟨K,?_⟩
  intro k hk n hn mem
  by_contra! rest
  let I := (Finset.range (k+1)).image f
  let g (p : ℕ) := p^n.factorization p
  let w (p : ℕ) := 1+1/(g p:ℚ)
  have sub : I ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have inj : Set.InjOn f (↑(Finset.range (k+1)) : Set ℕ) := inc.injective.injOn
  obtain ⟨x,hx⟩ := exterior_tuple (n.primeFactors \ I) g B rest
  have prodI : I.prod w = ∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)) := by
    rw [show I=(Finset.range (k+1)).image f from rfl, Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro j hj
    simp [g,(mem j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2]
  have bal : (∏ j, (1+1/(x j:ℚ)))*(∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)))=2 := by
    rw [hx,←prodI]
    change (n.primeFactors \ I).prod w * I.prod w=2
    rw [Finset.prod_sdiff sub]
    simpa [w,g] using balance_weight hn
  exact cap k hk x bal

/-- Both a separated alphabet and an alphabet of only two arbitrary values
force the exterior support to grow along any aperiodic prime ray. -/
theorem ray_few_choices_many_exterior (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (prime : ∀ i, (f i).Prime) (edge : ∀ i, f (i+1)+1=m i*f i)
    (aperiodic : ∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j)
    (N : ℕ) (alphabet :
      (∃ a b : ℕ, ∀ i ≥ N, m i=a ∨ m i=b) ∨
      (∀ i ≥ N, ∀ j ≥ N, m i < m j → 2*m i ≤ m j)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card := by
  rcases ray_integer_states_or_many_exterior B f m inc prime edge with ⟨D,t,range,carry⟩ | large
  · have per : ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
      rcases alphabet with ⟨a,b,letters⟩ | sep
      · exact ray_period_of_two_multipliers range carry letters
      · exact ray_period_of_separated_states range carry sep
    obtain ⟨K,d,_,pos,same⟩ := per
    obtain ⟨j,hj,diff⟩ := aperiodic K d pos
    exact (diff (same j hj)).elim
  · exact large

end Erdos1052.ForcedCore
