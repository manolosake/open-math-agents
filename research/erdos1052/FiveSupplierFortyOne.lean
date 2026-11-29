import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-!
# The three-prime supplier 41
-/

namespace Erdos1052.SupplierFortyOne

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2200000 in
private theorem shared_supplier_root_bound {β : ℕ → ℚ} (L : Finset ℕ)
    (prime : ∀ q∈L, q.Prime ∧ q≠2)
    (range : ∀ q∈L, 0≤β q ∧ β q≤((q:ℚ)+1)/((q:ℚ)-1))
    (at3 : β 3≤(56/41)*(82/81)) (at7 : β 7≤8/7)
    (shape : ∀ q∈L, ∃ k j : ℕ, 1≤k ∧ q+1=2^k*5^j) :
    ∏ q ∈ L, β q ≤ 1999/1000 := by
  classical
  let W (q : ℕ) : ℚ :=
    if q=3 then (56/41)*(82/81) else if q=7 then 8/7 else ((q:ℚ)+1)/((q:ℚ)-1)
  let F (i j : ℕ) : ℚ :=
    let q := 2^i*5^j-1
    if q≤800 then (if q.Prime then W q else 1) else if q%3≠0 then W q else 1
  let cap (j : ℕ) : ℚ :=
    let x : ℕ := 2^10*5^j
    (x:ℚ)/((x:ℚ)-2)
  have Wone (q : ℕ) (hq : 2≤q) : 1≤W q := by
    unfold W
    split_ifs
    · norm_num
    · norm_num
    · have hqQ : (2:ℚ)≤q := by exact_mod_cast hq
      exact (one_le_div (by linarith)).mpr (by linarith)
  have Fone (i j : ℕ) : 1≤F i j := by
    unfold F
    dsimp only
    split_ifs with small pp nz
    · exact Wone _ pp.two_le
    · rfl
    · exact Wone _ (by omega)
    · rfl
  have leW (q : ℕ) (hq : q∈L) : β q≤W q := by
    unfold W
    split_ifs with eq3 eq7
    · subst q
      exact at3
    · subst q
      exact at7
    · exact (range q hq).2
  have leF (q i j : ℕ) (hq : q∈L) (he : q+1=2^i*5^j) : β q≤F i j := by
    have repr : 2^i*5^j-1=q := by omega
    have nz : q%3≠0 ∨ q≤800 := by
      by_cases h : q≤800
      · exact Or.inr h
      · refine Or.inl fun rem => ?_
        have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime q hq).1).mp
          (Nat.dvd_of_mod_eq_zero rem)
        omega
    unfold F
    rw [repr]
    dsimp only
    split_ifs with small pp modq
    · exact leW q hq
    · exact (pp (prime q hq).1).elim
    · exact leW q hq
    · exact (modq (nz.resolve_right small)).elim
  choose! K J form using shape
  let C := L.filter fun q => J q<5
  let Z := L.filter fun q => ¬J q<5
  let D := C.filter fun q => K q≤10
  let T := C.filter fun q => ¬K q≤10
  have csub : C⊆L := Finset.filter_subset _ _
  have zsub : Z⊆L := Finset.filter_subset _ _
  have dsub : D⊆C := Finset.filter_subset _ _
  have tsub : T⊆C := Finset.filter_subset _ _
  let key (q : ℕ) := (K q,J q)
  let f (v : ℕ × ℕ) := F v.1 v.2
  have inj : ∀ q∈D, ∀ r∈D, key q=key r → q=r := by
    intro q hq r hr eq
    have ki : K q=K r := congrArg Prod.fst eq
    have ji : J q=J r := congrArg Prod.snd eq
    have h := (form q (csub (dsub hq))).2
    rw [ki,ji,←(form r (csub (dsub hr))).2] at h
    omega
  have sub : D.image key ⊆ (Finset.Icc 1 10) ×ˢ (Finset.range 5) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨(form q (csub (dsub hq))).1,(Finset.mem_filter.mp hq).2⟩,
      Finset.mem_range.mpr (Finset.mem_filter.mp (dsub hq)).2⟩
  have rectangle : ∏ q ∈ D, β q ≤ ∏ i ∈ Finset.Icc 1 10, ∏ j ∈ Finset.range 5, F i j := by
    calc
      _ ≤ ∏ q ∈ D, f (key q) := Finset.prod_le_prod (fun q hq => (range q (csub (dsub hq))).1)
        (fun q hq => leF q (K q) (J q) (csub (dsub hq)) (form q (csub (dsub hq))).2)
      _ = ∏ v ∈ D.image key, f v := (Finset.prod_image inj).symm
      _ ≤ ∏ v ∈ (Finset.Icc 1 10) ×ˢ (Finset.range 5), f v :=
        Finset.prod_le_prod_of_subset_of_one_le sub
          (fun v _ => zero_le_one.trans (Fone v.1 v.2)) (fun v _ _ => Fone v.1 v.2)
      _ = _ := Finset.prod_product _ _ f
  have tailK : ∏ q ∈ T, β q ≤ ∏ j ∈ Finset.range 5, cap j := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.range 5) (g := J)
      (fun q hq => Finset.mem_range.mpr (Finset.mem_filter.mp (tsub hq)).2) β]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq =>
      (range q (csub (tsub (Finset.mem_filter.mp hq).1))).1) ?_
    intro j _
    let U := T.filter fun q => J q=j
    have usub : U⊆T := Finset.filter_subset _ _
    calc
      _ ≤ ∏ q ∈ U, (((q:ℚ)+1)/((q:ℚ)-1)) :=
        Finset.prod_le_prod (fun q hq => (range q (csub (tsub (usub hq)))).1)
          (fun q hq => (range q (csub (tsub (usub hq)))).2)
      _ ≤ cap j := by
        have power : 1≤(5:ℕ)^j := Nat.one_le_pow _ _ (by decide)
        apply fiber_bound (u:=2^10*5^j) (by omega)
        intro q hq
        have jEq := (Finset.mem_filter.mp hq).2
        have kBig := (Finset.mem_filter.mp (usub hq)).2
        refine ⟨K q-10, by omega, ?_⟩
        calc
          q+1 = 2^(K q)*5^j := jEq ▸ (form q (csub (tsub (usub hq)))).2
          _ = 2^(K q-10)*(2^10*5^j) := by
            rw [←mul_assoc,←pow_add]
            congr 2
            omega
  have tailJ : ∏ q ∈ Z, β q ≤ (5:ℚ)^5/((5:ℚ)^5-3) := by
    refine (Finset.prod_le_prod (g := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
      (fun q hq => (range q (zsub hq)).1) (fun q hq => (range q (zsub hq)).2)).trans ?_
    apply zleaf_bound (z:=5) (by decide) 5 (by decide)
    intro q hq
    exact ⟨K q,J q,(form q (zsub hq)).1,by have := (Finset.mem_filter.mp hq).2; omega,
      (form q (zsub hq)).2⟩
  have nn (U : Finset ℕ) (sub : U⊆L) : 0≤∏ q ∈ U, β q :=
    Finset.prod_nonneg fun q hq => (range q (sub hq)).1
  have rectNN := (nn D (dsub.trans csub)).trans rectangle
  have tailNN := (nn T (tsub.trans csub)).trans tailK
  have numeric :
      ((∏ i ∈ Finset.Icc 1 10, ∏ j ∈ Finset.range 5, F i j)*(∏ j ∈ Finset.range 5, cap j))*
        ((5:ℚ)^5/((5:ℚ)^5-3)) ≤ (1999/1000:ℚ) := by
    decide +kernel
  calc
    _ = (∏ q ∈ C, β q)*(∏ q ∈ Z, β q) :=
      (Finset.prod_filter_mul_prod_filter_not L (fun q => J q<5) β).symm
    _ = ((∏ q ∈ D, β q)*(∏ q ∈ T, β q))*(∏ q ∈ Z, β q) := by
      rw [Finset.prod_filter_mul_prod_filter_not C (fun q => K q≤10) β]
    _ ≤ _ := mul_le_mul (mul_le_mul rectangle tailK (nn T (tsub.trans csub)) rectNN) tailJ
      (nn Z zsub) (mul_nonneg rectNN tailNN)
    _ ≤ _ := numeric


private theorem supplier_of_41_lower_bound {p : ℕ} (prime : p.Prime) (odd : p≠2)
    (div : 41∣p+1) : 163≤p := by
  have parity := Nat.odd_iff.mp (prime.odd_of_ne_two odd)
  obtain ⟨k,eq⟩ := div
  by_contra! small
  have smallK : k<4 := by omega
  have even : k%2=0 := by omega
  have positive : 0<k := by omega
  have exactK : k=2 := by omega
  have eqp : p=81 := by omega
  exact (by decide : ¬(81:ℕ).Prime) (eqp ▸ prime)

set_option maxRecDepth 12000 in
theorem five_shared_three_and_seven_a_bound {a e s : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (emin : 41≤e) (source3 : 3∣s+1)
    (sole3 : ∀ p∈P, 3∣p+1 → p=s)
    (sole7 : ∀ p∈P, 7∣p+1 → p=s)
    (size : s = 41 ∨ 83 ≤ s) : a≤19 := by
  by_contra! amin
  let β (p : ℕ) : ℚ :=
    if p=3 then (56/41)*(82/81) else if p=7 then 8/7 else if p=41 ∧ s=41 then (42/41)*(82/81) else ((p:ℚ)+1)/((p:ℚ)-1)
  have brange (p : ℕ) (hp : p∈P) :
      1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    unfold β
    split_ifs with h3 h7 h41
    · subst p
      norm_num
    · subst p
      norm_num
    · rcases h41 with ⟨rfl,_⟩
      norm_num
    · have hp0 := (prime p hp).1.two_le
      have pq : (2:ℚ)≤p := by exact_mod_cast hp0
      refine ⟨?_,le_rfl⟩
      have pos : (0:ℚ)<p := by linarith
      rw [show 1+1/(p:ℚ)=((p:ℚ)+1)/p by field_simp]
      apply (div_le_div_iff₀ pos (by linarith)).mpr
      nlinarith
  have edge (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (div : c∣p+1)
      (least : ∀ t : ℕ, t.Prime → t≠2 → t∉({5}:Finset ℕ) → t∣p+1 → c≤t)
      (special : β c≠((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*β p≤β c := by
    have kind : c=3 ∨ c=7 ∨ (c=41 ∧ s=41) := by
      by_cases h3 : c=3
      · exact Or.inl h3
      by_cases h7 : c=7
      · exact Or.inr (Or.inl h7)
      by_cases h41 : c=41 ∧ s=41
      · exact Or.inr (Or.inr h41)
      exact (special (by simp [β,h3,h7,h41])).elim
    rcases kind with rfl|rfl|⟨rfl,s41⟩
    · have same := sole3 p hp div
      subst p
      rcases size with rfl|big
      · norm_num [β]
      · have sQ : (83 : ℚ) ≤ (s : ℚ) := by exact_mod_cast big
        have not3 : s≠3 := by omega
        have not7 : s≠7 := by omega
        have not41 : s≠41 := by omega
        have ratio : ((s:ℚ)+1)/((s:ℚ)-1)≤42/41 := by
          apply (div_le_iff₀ (by linarith)).mpr
          linarith
        have charge : β s ≤ 42/41 := by simpa [β,not3,not7,not41] using ratio
        calc
          _ ≤ (1+1/(3:ℚ))*(42/41) := mul_le_mul_of_nonneg_left charge (by norm_num)
          _ ≤ β 3 := by norm_num [β]
    · have same := sole7 p hp div
      subst p
      have impossible := least 3 (by decide) (by decide) (by decide) source3
      omega
    · have floor := supplier_of_41_lower_bound (prime p hp).1 (prime p hp).2 div
      have bigQ : (163:ℚ)≤(p:ℚ) := by exact_mod_cast floor
      have term : ((p:ℚ)+1)/((p:ℚ)-1)≤82/81 := by
        apply (div_le_iff₀ (by linarith)).mpr
        linarith
      have bound : β p≤82/81 := by
        simpa [β,show p≠3 by omega,show p≠7 by omega,show p≠41 by omega] using term
      calc
        _ ≤ (1+1/(41:ℚ))*(82/81) := mul_le_mul_of_nonneg_left bound (by norm_num)
        _ = β 41 := by norm_num [β,s41]
  obtain ⟨L,sub,leaves,lower⟩ :=
    master_gen prime (hK5 e) (by positivity) balance β brange edge
  have shape (q : ℕ) (hq : q∈L) : ∃ (i j : ℕ), ((1 : ℕ) ≤ i) ∧ q + 1 = 2 ^ i * 5 ^ j := by
    obtain ⟨i,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q+1≠0)
      (fun c cp c2 hd => Finset.mem_singleton.mp (leaves q hq c cp c2 hd))
    refine ⟨i,j,?_,eq⟩
    by_contra! low
    have iz : i=0 := by omega
    have qo := Nat.odd_iff.mp ((prime q (sub hq)).1.odd_of_ne_two (prime q (sub hq)).2)
    have fo := Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=j))
    simp only [iz,pow_zero,one_mul] at eq
    omega
  have nonneg (q : ℕ) (hq : q∈L) : 0≤β q := by
    have positive : (0:ℚ)≤1/(q:ℚ) := by positivity
    have lo := (brange q (sub hq)).1
    linarith
  have upper := shared_supplier_root_bound L (fun q hq => prime q (sub hq))
    (fun q hq => ⟨nonneg q hq,(brange q (sub hq)).2⟩) (by norm_num [β]) (by norm_num [β]) shape
  have prodNN : 0≤∏ q ∈ L, β q := Finset.prod_nonneg nonneg
  have seed : (((1+5^e:ℕ):ℚ)/((5^e:ℕ):ℚ)) = 1+1/(5:ℚ)^e := by
    push_cast
    rw [add_div,div_self (by positivity),add_comm]
  rw [seed] at lower
  have coeff (b : ℚ) (hb : 1≤b) {i j : ℕ} (h : i≤j) : 1+1/b^j≤1+1/b^i :=
    add_le_add_right (one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_right₀ hb h)) 1
  have contra : (2:ℚ)<2 := calc
    2 ≤ _ := lower
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(∏ q ∈ L, β q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (coeff 2 (by norm_num) (by omega))
        (coeff 5 (by norm_num) emin) (by positivity) (by positivity)) prodNN
    _ ≤ (1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*(1999/1000) := mul_le_mul_of_nonneg_left upper (by positivity)
    _ < 2 := by decide +kernel
  exact lt_irrefl _ contra

theorem five_joint_supplier_a_bound {a e s : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (emin : 41≤e) (source3 : 3∣s+1)
    (sole3 : ∀ p∈P, 3∣p+1 → p=s)
    (sole7 : ∀ p∈P, 7∣p+1 → p=s)
    (size : s = 41 ∨ 83 ≤ s)
    (_no41 : s=41 → ∀ p∈P, ¬41∣p+1) : a≤19 :=
  five_shared_three_and_seven_a_bound prime balance emin source3 sole3 sole7 size

theorem five_supplier41_a_bound {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P, p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (emin : 41≤e) (sole3 : ∀ p∈P, 3∣p+1 → p=41)
    (sole7 : ∀ p∈P, 7∣p+1 → p=41) (no41 : ∀ p∈P, ¬41∣p+1) : a≤19 :=
  five_joint_supplier_a_bound prime balance emin (by decide) sole3 sole7 (Or.inl rfl) (fun _ => no41)

private theorem supplier41_thirteen_binary {a : ℕ} (residue : a%4=2) :
    13∣2^a+1 ↔ 3∣a := by
  constructor
  · intro div
    have cast := (ZMod.natCast_eq_zero_iff (2^a+1) 13).mpr div
    push_cast at cast
    have neg : (2:ZMod 13)^a = -1 := by linear_combination cast
    have period : (2:ZMod 13)^12=1 := by decide +kernel
    have powEq : (2:ZMod 13)^a = (2:ZMod 13)^(a%12) := calc
      _ = (2:ZMod 13)^(a%12+12*(a/12)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]
    rw [powEq] at neg
    have cases : a%12=2 ∨ a%12=6 ∨ a%12=10 := by omega
    rcases cases with two|six|ten
    · rw [two] at neg
      exact ((by decide : (2:ZMod 13)^2≠ -1) neg).elim
    · omega
    · rw [ten] at neg
      exact ((by decide : (2:ZMod 13)^10≠ -1) neg).elim
  · intro d
    exact (by decide : 13∣1+(2:ℕ)^6).trans
      (by simpa only [Nat.add_comm 1 (2^a)] using
        one_add_pow_dvd_of_odd_mul (z:=2) (e0:=6) (show a%(2*6)=6 by omega))

end Erdos1052.SupplierFortyOne
