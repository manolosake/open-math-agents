import research.erdos1052.ForcedCore

/-! Removing a known core from a divisibility constraint counts each used odd factor once. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators

theorem residual_ledger_of_known_core {P B L F : Finset ℕ} {d a b j u : ℕ}
    (sub : B⊆P) (dB : d∈B) (disjoint : Disjoint F L)
    (split : B.erase d=F∪L) (factors : shifts B=2^j*3^u*supportProd L)
    (u_le : u≤b) (positive : 0<supportProd L)
    (original : shifts P∣2^a*3^b*supportProd (P.erase d)) :
    shifts (P\B)∣2^a*(3^(b-u)*supportProd F)*supportProd (P\B) := by
  let R := P\B
  have freeSub : F⊆B.erase d := split ▸ Finset.subset_union_left
  have usedSub : L⊆B.erase d := split ▸ Finset.subset_union_right
  have used : L⊆P.erase d := by
    intro p h
    obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (usedSub h)
    exact Finset.mem_erase.mpr ⟨pd,sub pB⟩
  have rest : P.erase d\L=R∪F := by
    ext p
    simp only [R,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union]
    constructor
    · rintro ⟨⟨pd,pP⟩,notL⟩
      by_cases pB : p∈B
      · have union : p∈F∪L := split ▸ Finset.mem_erase.mpr ⟨pd,pB⟩
        exact Or.inr ((Finset.mem_union.mp union).resolve_right notL)
      · exact Or.inl ⟨pP,pB⟩
    · rintro (⟨pP,notB⟩|pF)
      · exact ⟨⟨fun eq => notB (eq.symm ▸ dB),pP⟩,
          fun h => notB (Finset.mem_of_mem_erase (usedSub h))⟩
      · obtain ⟨pd,pB⟩ := Finset.mem_erase.mp (freeSub pF)
        exact ⟨⟨pd,sub pB⟩,fun h => Finset.disjoint_left.mp disjoint pF h⟩
  have noOverlap : Disjoint R F := Finset.disjoint_left.mpr
    (fun p hp hf => (Finset.mem_sdiff.mp hp).2 (Finset.mem_of_mem_erase (freeSub hf)))
  have numerator : shifts R*shifts B=shifts P := Finset.prod_sdiff (f:=fun p => 1+p) sub
  have denominator := Finset.prod_sdiff (f:=fun p=>p) used
  rw [rest,Finset.prod_union noOverlap] at denominator
  have consume : (3^u*supportProd L)*shifts R∣shifts P := by
    refine ⟨2^j,?_⟩
    rw [←numerator,factors]
    ring
  have combined := consume.trans original
  have pow3 : (3:ℕ)^b=3^u*3^(b-u) := by
    rw [←pow_add,show u+(b-u)=b by omega]
  have rearrange : 2^a*3^b*supportProd (P.erase d) =
      (3^u*supportProd L)*(2^a*(3^(b-u)*supportProd F)*supportProd R) := by
    rw [pow3,show supportProd (P.erase d)=(supportProd R*supportProd F)*supportProd L from denominator.symm]
    ring
  rw [rearrange] at combined
  exact Nat.dvd_of_mul_dvd_mul_left (mul_pos (by positivity) positive) combined

theorem residual_ledger_after_first {T : Finset ℕ} {a p u d C : ℕ}
    (mem : p∈T) (positive : 0<d) (shape : p+1=2^u*d) (div : d∣C)
    (ledger : shifts T∣2^a*C*supportProd T) :
    shifts (T.erase p)∣2^a*((C/d)*p)*supportProd (T.erase p) := by
  have numerator : (p+1)*shifts (T.erase p)=shifts T := by
    simpa only [shifts,Nat.add_comm 1] using Finset.mul_prod_erase T (fun r : ℕ => r+1) mem
  have denominator : p*supportProd (T.erase p)=supportProd T :=
    Finset.mul_prod_erase T (fun r : ℕ => r) mem
  have consume : d*shifts (T.erase p)∣shifts T := by
    refine ⟨2^u,?_⟩
    rw [←numerator,shape]
    ring
  have combined := consume.trans ledger
  have rearrange : 2^a*C*supportProd T=d*(2^a*((C/d)*p)*supportProd (T.erase p)) := by
    conv_lhs => rw [←Nat.div_mul_cancel div,←denominator]
    ring
  rw [rearrange] at combined
  exact Nat.dvd_of_mul_dvd_mul_left positive combined

end Erdos1052.ForcedCore
