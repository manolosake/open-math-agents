import BandwidthFiveCertified
import BandwidthCircularTrace
import OMAStatements.S_oeis_a259783

open BandwidthFiveCertified BandwidthFiveWitness BandwidthDigits BandwidthField Polynomial Finset

namespace BandwidthCertificateStart

theorem small_counts (n : ℕ) (hn : n ≤ 11) :
    OMA.S_oeis_a259783.sequence n=numDerangements n := by
  classical
  let A := (univ : Finset (Equiv.Perm (Fin n))).filter
    fun σ => ∀ i : Fin n,σ i≠i ∧ Nat.dist (σ i).val i.val ≤ 10
  have equivalent : ∀ σ : Equiv.Perm (Fin n), σ∈A ↔ σ∈derangements (Fin n) := by
    intro σ
    simp only [A,mem_filter,mem_univ,true_and]
    constructor
    · exact fun h i => (h i).1
    · intro h i
      refine ⟨h i,?_⟩
      have hi := i.isLt
      have hv := (σ i).isLt
      unfold Nat.dist
      omega
  let e : ↥A ≃ derangements (Fin n) :=
    { toFun := fun p => ⟨p.val,(equivalent p.val).mp p.property⟩
      invFun := fun p => ⟨p.val,(equivalent p.val).mpr p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change A.card=_
  rw [←Fintype.card_coe,Fintype.card_congr e,card_derangements_fin_eq_numDerangements]

def firstTwelve : ℕ := 1766847170090694829447186936379864556771338712090987132955004352195461121

set_option maxRecDepth 8000 in
set_option maxHeartbeats 9000000 in
lemma first_block : sn % b^12=firstTwelve := by decide +kernel

theorem observed (i : ℕ) (hi : i<12) : (reduce S).coeff i=(OMA.S_oeis_a259783.sequence i : ZMod 5) := by
  have hil : i<len := by unfold len; omega
  have d : S.coeff i=digit b sn i := ofFn_coeff_eq_val_of_lt (fun j : Fin len => digit b sn j.val) hil
  rw [reduce,coeff_map,d,←digit_mod_prefix (b:=b) (x:=sn) hi,first_block,small_counts i (by omega)]
  interval_cases i <;> decide +kernel

theorem remaining
    (rest : ∀ i : ℕ, 12 ≤ i → i<185780 → (reduce S).coeff i =
      (BandwidthCircularTrace.distribution (w:=10) (by decide) i (BandwidthCircularTrace.observed 10 i) : ZMod 5)) :
    ∀ r, r<92890 → ∀ v : Fin r → ℚ, ∃ n<92890, (OMA.S_oeis_a259783.sequence (n+1+r) : ℚ) ≠
      ∑ j : Fin r,v j*(OMA.S_oeis_a259783.sequence (n+1+j.val):ℚ) := by
  apply BandwidthFiveCertified.obstruction
  intro i hi
  by_cases start : i<12
  · exact observed i start
  · rw [BandwidthCircularTrace.closed_trace]
    exact rest i (by omega) hi

end BandwidthCertificateStart
