import research.erdos1052.ForcedCore
import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2

/-!
# Concrete instances of the pure shift-child premises

The known unitary perfect numbers 87360 and 146361946186458562560000
realize distinct seed pairs in the core-coprime regime of @DPS0340.
The larger example is due to Wall.
-/

namespace Erdos1052.ForcedCore

def PureSeedExample (c a : ℕ) (S : Finset ℕ) (p r : ℕ) : Prop :=
  let b := 2^a*c
  let u := sigma b
  let x := ordCompl[2] (1+p)
  let y := ordCompl[2] (1+r)
  5 ≤ a ∧ 4 ≤ S.card ∧ (∀ q ∈ S, 3 ≤ q ∧ q ≤ u ∧ q.Prime ∧ ¬q ∣ b) ∧
    u*shifts S = (2*b)*supportProd S ∧
    p.Prime ∧ r.Prime ∧ p*r ∣ 2^a+1 ∧ p ∈ S ∧ r ∈ S ∧ p≠r ∧ 3<p ∧ 3<r ∧
    1<x ∧ 1<y ∧ Nat.Coprime (1+p) c ∧ Nat.Coprime (1+r) c ∧
    Nat.Coprime x y ∧ Nat.Coprime (x*y) (2^a+1) ∧ Squarefree (x*y) ∧
    x*y ∣ supportProd ((S.erase p).erase r)

theorem pure_seed_87360 : PureSeedExample 1 6 {3,5,7,13} 5 13 := by
  unfold PureSeedExample
  decide +kernel

theorem pure_seed_wall : PureSeedExample 625 18 {3,7,11,13,19,37,79,109,157,313} 13 37 := by
  unfold PureSeedExample
  decide +kernel

theorem registered_pure_seed_examples :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2 ↔
      ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
        ∃ B : ℕ, ∀ a S p r, PureSeedExample c a S p r → min p r ≤ B := by
  constructor
  · intro H c hc hpow
    obtain ⟨B,bound⟩ := H c hc hpow
    refine ⟨B,?_⟩
    intro a S p r w
    obtain ⟨ha,sz,d,eq,pp,rp,pair,pm,rm,ne,p3,r3,x,y,pc,rc,xy,seed,sq,div⟩ := w
    exact bound a S ha sz (fun q hq => Finset.mem_Icc.mpr ⟨(d q hq).1,(d q hq).2.1⟩)
      (fun q hq => (d q hq).2.2) eq p r pp rp pair pm rm ne p3 r3 x y pc rc xy seed sq div
  · intro H c hc hpow
    obtain ⟨B,bound⟩ := H c hc hpow
    refine ⟨B,?_⟩
    intro a S b u ha sz sub d eq p r pp rp pair pm rm ne p3 r3 x y pc rc xy seed sq div
    apply bound
    exact ⟨ha,sz,fun q hq => ⟨(Finset.mem_Icc.mp (sub hq)).1,(Finset.mem_Icc.mp (sub hq)).2,
      (d q hq)⟩,eq,pp,rp,pair,pm,rm,ne,p3,r3,x,y,pc,rc,xy,seed,sq,div⟩

theorem pure_example_minima {B C : ℕ}
    (h1 : ∀ a S p r, PureSeedExample 1 a S p r → min p r ≤ B)
    (h625 : ∀ a S p r, PureSeedExample 625 a S p r → min p r ≤ C) :
    5 ≤ B ∧ 13 ≤ C := ⟨h1 _ _ _ _ pure_seed_87360,h625 _ _ _ _ pure_seed_wall⟩

end Erdos1052.ForcedCore
