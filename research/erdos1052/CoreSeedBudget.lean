import research.erdos1052.CyclotomicTerminals
import research.erdos1052.PureSeedExamples

/-!
# Core factors and pure prime divisors of the exponent seed

Split each factor in the unitary divisor sum by its gcd with the fixed
odd core. Their gcds multiply to exactly the core. This charges repeated
seed factors and shifts meeting the core against the same finite supply.
The remaining seed factors are distinct support primes. Combining the
identity with the cyclotomic divisor bound gives a lower bound on the
number of pure seeds in @DPS0340's reduction.
-/

namespace Erdos1052.ForcedCore

def seedSupport (a : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (· ∣ 2^a+1)

def pureSeedSupport (c a : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (seedSupport a S).filter fun q => Nat.Coprime (1+q) c

theorem support_coprime_core {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) :
    Nat.Coprime c (supportProd S) :=
  Nat.coprime_prod_right_iff.mpr fun q hq => ((H.primes q hq).1.coprime_iff_not_dvd.mpr
    (H.primes q hq).2).symm

theorem seed_dvd_core_support {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (ha : 0<a) :
    2^a+1 ∣ c*supportProd S := by
  let k := 2^a+1
  have div : k ∣ 2^(a+1)*(c*supportProd S) := by
    have eq : 2^(a+1)*(c*supportProd S)=k*sigma c*shifts S := by
      rw [H.balance]
      rw [pow_succ]
      ring
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_right k _) _
  exact ((Nat.coprime_two_right.mpr (exponent_seed_odd ha)).pow_right _).dvd_of_dvd_mul_left div

private theorem gcd_support_product (k : ℕ) (S : Finset ℕ) (pr : ∀ q ∈ S, q.Prime) :
    Nat.gcd k (supportProd S) = supportProd (S.filter (· ∣ k)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportProd]
  | @insert q D out ih =>
    have pq := pr q (Finset.mem_insert_self ..)
    have rest (x : ℕ) (hx : x ∈ D) := pr x (Finset.mem_insert_of_mem hx)
    have co : Nat.Coprime q (supportProd D) := Nat.coprime_prod_right_iff.mpr fun x hx =>
      pq.coprime_iff_not_dvd.mpr fun hd => out (((rest x hx).dvd_iff_eq pq.ne_one).mp hd ▸ hx)
    have insertProd : supportProd (insert q D)=q*supportProd D := by simp [supportProd,out]
    rw [insertProd,co.gcd_mul k,ih rest]
    by_cases dk : q ∣ k
    · have hq : q ∉ D.filter (· ∣ k) := fun h => out (Finset.mem_filter.mp h).1
      simp [Nat.gcd_eq_right_iff_dvd.mpr dk,Finset.filter_insert,dk,supportProd,hq]
    · have hg := (pq.coprime_iff_not_dvd.mpr dk).symm.gcd_eq_one
      simp [hg,Finset.filter_insert,dk]

theorem divisor_core_factorization {a c x : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (div : x ∣ c*supportProd S) :
    x = Nat.gcd c x*supportProd (S.filter (· ∣ x)) := by
  have h := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (support_coprime_core H)).mpr div
  rw [gcd_support_product _ S (fun q hq => (H.primes q hq).1),Nat.gcd_comm x c] at h
  exact h.symm

theorem seed_core_factorization {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (ha : 0<a) :
    2^a+1 = Nat.gcd c (2^a+1)*supportProd (seedSupport a S) := by
  exact divisor_core_factorization H (seed_dvd_core_support H ha)

private theorem gcd_shifts_dvd_product (c : ℕ) (S : Finset ℕ) :
    Nat.gcd c (shifts S) ∣ ∏ q ∈ S, Nat.gcd c (1+q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shifts]
  | @insert q S hq ih =>
    have eq : shifts (insert q S)=(1+q)*shifts S := by simp [shifts,hq]
    rw [eq,Finset.prod_insert hq]
    exact (gcd_mul_dvd_mul_gcd c (1+q) (shifts S)).trans (Nat.mul_dvd_mul_left _ ih)

theorem exact_core_gcd_balance {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (hc : Odd c) :
    Nat.gcd c (2^a+1)*Nat.gcd c (sigma c)*(∏ q ∈ S, Nat.gcd c (1+q)) = c := by
  classical
  let Q := 2^(a+1)*supportProd S
  have co : Nat.Coprime c Q := ((Nat.coprime_two_right.mpr hc).pow_right _).mul_right (support_coprime_core H)
  have clean (x : ℕ) : Nat.Coprime (Nat.gcd c x) Q := co.coprime_dvd_left (Nat.gcd_dvd_left ..)
  have cop := ((clean (2^a+1)).mul_left (clean (sigma c))).mul_left
    (Nat.coprime_prod_left_iff.mpr (fun q (_ : q ∈ S) => clean (1+q)))
  have eq : (2^a+1)*sigma c*shifts S=c*Q := by
    rw [H.balance]
    dsimp [Q]
    rw [pow_succ]
    ring
  apply Nat.dvd_antisymm
  · apply cop.dvd_of_dvd_mul_right
    rw [← eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..))
      (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.gcd_dvd_right c (1+q))
  · have h := gcd_mul_dvd_mul_gcd c ((2^a+1)*sigma c) (shifts S)
    change Nat.gcd c ((2^a+1)*sigma c*shifts S) ∣ _ at h
    rw [eq,Nat.gcd_eq_left (dvd_mul_right c Q)] at h
    exact h.trans (Nat.mul_dvd_mul (gcd_mul_dvd_mul_gcd c _ _) (gcd_shifts_dvd_product c S))

theorem seed_odd_count {a c : ℕ} {S : Finset ℕ} (H : Completion a c S) (ha : 0<a)
    (ho : ∀ q ∈ S, q ≠ 2) :
    oddFactorCount (2^a+1)=oddFactorCount (Nat.gcd c (2^a+1))+(seedSupport a S).card := by
  let T := seedSupport a S
  have sub : T ⊆ S := Finset.filter_subset _ _
  have pos : 0<supportProd T := Finset.prod_pos fun q hq => (H.primes q (sub hq)).1.pos
  have factor := congrArg oddFactorCount (seed_core_factorization H ha)
  rw [oddFactorCount_mul (Nat.gcd_pos_of_pos_left _ H.core_pos).ne' pos.ne'] at factor
  have sum := oddFactorCount_prod T id fun q hq => (H.primes q (sub hq)).1.pos
  change oddFactorCount (supportProd T) = ∑ q ∈ T, oddFactorCount q at sum
  have all : (∑ q ∈ T, oddFactorCount q)=T.card := by
    calc
      _ = ∑ _q ∈ T, (1 : ℕ) := Finset.sum_congr rfl fun q hq =>
        oddFactorCount_prime (H.primes q (sub hq)).1 (ho q (sub hq))
      _ = _ := by simp
  exact factor.trans (congrArg (_+·) (sum.trans all))

theorem core_hit_count_budget {c a : ℕ} {S T : Finset ℕ} (H : Completion a c S)
    (hc : Odd c) (into : T ⊆ S) :
    oddFactorCount (Nat.gcd c (2^a+1))+oddFactorCount (Nat.gcd c (sigma c))+
      (T.filter (fun q => ¬Nat.Coprime (1+q) c)).card ≤ oddFactorCount c := by
  classical
  let D := T.filter fun q => ¬Nat.Coprime (1+q) c
  have sub : D ⊆ S := (Finset.filter_subset _ _).trans into
  have nz (x : ℕ) := (Nat.gcd_pos_of_pos_left x hc.pos).ne'
  have eq := congrArg oddFactorCount (exact_core_gcd_balance H hc)
  rw [oddFactorCount_mul (mul_ne_zero (nz _) (nz _)) (Finset.prod_ne_zero_iff.mpr (fun q _ => nz (1+q))),
    oddFactorCount_mul (nz _) (nz _),oddFactorCount_prod S _ (fun q _ => Nat.gcd_pos_of_pos_left _ hc.pos)] at eq
  have lower : D.card ≤ ∑ q ∈ S, oddFactorCount (Nat.gcd c (1+q)) := calc
    _ = ∑ _q ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ D, oddFactorCount (Nat.gcd c (1+q)) := by
      apply Finset.sum_le_sum
      intro q hq
      have bad : ¬ Nat.Coprime (1+q) c := (Finset.mem_filter.mp (show q ∈ D from hq)).2
      have ne : Nat.gcd c (1+q) ≠ 1 := fun e => bad (show Nat.Coprime c (1+q) from e).symm
      have pos := Nat.gcd_pos_of_pos_left (1+q) hc.pos
      exact oddFactorCount_pos_of_odd (by omega) (hc.of_dvd_nat (Nat.gcd_dvd_left c (1+q)))
    _ ≤ _ := Finset.sum_le_sum_of_subset sub
  change _+_+D.card ≤ _
  omega

theorem seed_divisor_count_le_pure_seeds {a c : ℕ} {S : Finset ℕ} (H : Completion a c S)
    (ha : 0<a) (hc : Odd c) (ho : ∀ q ∈ S, q ≠ 2) :
    (ordCompl[2] a).divisors.card + oddFactorCount (Nat.gcd c (sigma c)) ≤
      oddFactorCount c+(pureSeedSupport c a S).card := by
  classical
  let T := seedSupport a S
  let D := T.filter fun q => ¬ Nat.Coprime (1+q) c
  have core := core_hit_count_budget H hc (T := T) (Finset.filter_subset _ _)
  change oddFactorCount (Nat.gcd c (2^a+1))+oddFactorCount (Nat.gcd c (sigma c))+D.card ≤ _ at core
  have card : (pureSeedSupport c a S).card + D.card = (seedSupport a S).card :=
    Finset.card_filter_add_card_filter_not (s := T) (fun q => Nat.Coprime (1+q) c)
  have seed := seed_odd_count H ha ho
  have tau := oddpart_divisor_count_le_seed ha
  omega

end Erdos1052.ForcedCore
