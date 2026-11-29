import research.erdos1052.FiveSmallSupplier

/-!
# The remaining exceptional supplier 29

This verifies the seed argument in @MacChan1203's note 224098. An
occurrence of 29 in the dyadic seed forces 113, a second supplier of 3.
-/

namespace Erdos1052.ForcedCore

private theorem cycle29 {x : ZMod 29} {d : ℕ} (period : x^d=1) (j : ℕ) :
    x^j=x^(j%d) := by
  calc
    x^j = x^(j%d+d*(j/d)) := congrArg (fun i : ℕ => x^i) (Nat.mod_add_div j d).symm
    _ = _ := by rw [pow_add,pow_mul,period,one_pow,mul_one]

theorem five_small_supplier29_edge {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_e : Even e) (mem : 29 ∈ P)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=29) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=29*k ∧ k%6=4 ∧ 115≤p := by
  apply five_small_supplier_unseeded_edge prime balance mem (by decide) (by decide) _ _ only
  · intro div
    have zero := (ZMod.natCast_eq_zero_iff (2^a+1) 29).mpr div
    push_cast at zero
    rw [cycle29 (show (2:ZMod 29)^28=1 by decide +kernel) a] at zero
    have table : ∀ i : Fin 28, (2:ZMod 29)^i.val+1=0 → i.val=14 := by decide +kernel
    have exponent := table ⟨a%28,Nat.mod_lt _ (by decide)⟩ zero
    have lift := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z := 2) (e0 := 14) (e := a) exponent
    have forced : 113 ∣ 2^a+1 := by rw [Nat.add_comm]; exact (show 113 ∣ 1+2^14 by decide).trans lift
    have hK (p : ℕ) (hp : p.Prime) (h : p ∣ 5^e) : p ∈ ({5} : Finset ℕ) :=
      Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h))
    have fromTwo := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts prime hK balance).2.1
    have mem113 := fromTwo 113 (by decide) (by decide) (by decide) forced
    have conflict := only 113 mem113 (by decide)
    norm_num at conflict
  · intro div
    have zero := (ZMod.natCast_eq_zero_iff (1+5^e) 29).mpr div
    push_cast at zero
    rw [cycle29 (show (5:ZMod 29)^14=1 by decide +kernel) e] at zero
    have table : ∀ i : Fin 14, i.val%2=0 → 1+(5:ZMod 29)^i.val≠0 := by decide +kernel
    exact table ⟨e%14,Nat.mod_lt _ (by decide)⟩
      ((Nat.mod_mod_of_dvd e (by decide : 2 ∣ 14)).trans (Nat.even_iff.mp even_e)) zero


private theorem first_or_later {q p k first cutoff : ℕ}
    (prime : p.Prime) (succ : p+1=q*k) (class_k : k%6=4)
    (small : ∀ i : Fin cutoff, i.val%6=4 → (q*i.val-1).Prime → q*i.val-1=first) :
    p=first ∨ q*cutoff-1≤p := by
  have repr : q*k-1=p := by omega
  by_cases lt : k<cutoff
  · exact Or.inl (repr.symm.trans (small ⟨k,lt⟩ class_k (repr.symm ▸ prime)))
  · rw [←repr]
    exact Or.inr (Nat.sub_le_sub_right (Nat.mul_le_mul_left q (by omega : cutoff≤k)) 1)

theorem five_named_supplier_gaps {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*5^e*(∏ p ∈ P, p))
    (even_a : Even a) (even_e : Even e) (qP : q ∈ P)
    (candidates : q=11 ∨ q=23 ∨ q=29 ∨ q=47 ∨ q=59)
    (only : ∀ p ∈ P, 3 ∣ p+1 → p=q) :
    ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧
      ((q=11 ∧ (p=43 ∨ 109≤p)) ∨ (q=23 ∧ (p=229 ∨ 367≤p)) ∨
       (q=29 ∧ (p=463 ∨ 811≤p)) ∨ (q=47 ∧ (p=751 ∨ 1033≤p)) ∨
       (q=59 ∧ (p=1297 ∨ 2713≤p))) := by
  have edge : ∃ p ∈ P, ∃ k : ℕ, p+1=q*k ∧ k%6=4 ∧ 4*q-1≤p := by
    by_cases special : q=29
    · subst q
      exact five_small_supplier29_edge prime balance even_e qP only
    · exact five_small_supplier_edge prime balance even_a even_e qP (by omega) (by omega) only
  obtain ⟨p,hp,k,succ,cl,_⟩ := edge
  have pp := (prime p hp).1
  refine ⟨p,hp,k,succ,cl,?_⟩
  rcases candidates with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl ⟨rfl,first_or_later (cutoff:=10) pp succ cl (by decide +kernel)⟩
  · exact Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=16) pp succ cl (by decide +kernel)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=28) pp succ cl (by decide +kernel)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,first_or_later (cutoff:=22) pp succ cl (by decide +kernel)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,first_or_later (cutoff:=46) pp succ cl (by decide +kernel)⟩)))

end Erdos1052.ForcedCore
