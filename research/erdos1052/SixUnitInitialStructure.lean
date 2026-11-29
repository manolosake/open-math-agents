import research.erdos1052.BudgetedCoreRemoval

/-! The five mandatory primes determine the initial residual supply and interval. -/

namespace Erdos1052.ForcedCore

open scoped BigOperators

def sixUnitCore : Finset ℕ := {5,7,23,137,547}

theorem six_unit_initial_structure {a : ℕ} {P : Finset ℕ} (sub : sixUnitCore⊆P)
    (ledger : shifts P∣2^a*3^6*supportProd (P.erase 547))
    (hi : 2188*shifts P<4374*supportProd P)
    (lo : 2^256*4374*supportProd P≤(2^256+1)*2188*shifts P) :
    let R := P\sixUnitCore
    shifts R∣2^a*(3^3*supportProd ({5,7}:Finset ℕ))*supportProd R ∧
      2048*shifts R<2835*supportProd R ∧
      2^256*2835*supportProd R≤(2^256+1)*2048*shifts R := by
  let R := P\sixUnitCore
  have supply : shifts R∣2^a*(3^3*supportProd ({5,7}:Finset ℕ))*supportProd R := by
    exact residual_ledger_of_known_core (B:=sixUnitCore) (L:={23,137})
      (u:=3) (j:=10) sub (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide) (by decide +kernel) ledger
  have gapNum : shifts R * 87118848=shifts P := by
    have split : shifts R*shifts sixUnitCore=shifts P := Finset.prod_sdiff (f:=fun p=>1+p) sub
    exact (show shifts sixUnitCore=87118848 by decide +kernel) ▸ split
  have gapDen : supportProd R * 60325895=supportProd P := by
    have split : supportProd R*supportProd sixUnitCore=supportProd P := Finset.prod_sdiff (f:=fun p=>p) sub
    exact (show supportProd sixUnitCore=60325895 by decide +kernel) ▸ split
  rw [←gapNum,←gapDen] at lo hi
  refine ⟨supply,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=93074238)
    convert hi using 1 <;> ring
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0<93074238)
    convert lo using 1 <;> ring

end Erdos1052.ForcedCore
