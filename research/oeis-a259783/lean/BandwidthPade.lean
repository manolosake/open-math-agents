import BandwidthHankel

open Polynomial Finset

namespace BandwidthPade

variable {K : Type*} [Field K]

/-- A finite Padé certificate forces the shifted square Hankel block to have full rank.
The proof uses only the first two times the dimension many coefficients. -/
theorem hankel {d : ℕ} (hd : 0 < d) (S P Q : K[X])
    (hp : P.natDegree < d) (hq : Q.natDegree = d) (cop : IsCoprime P Q)
    (cert : X^(d+d) ∣ S*Q-P) :
    (Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val))).det ≠ 0 := by
  classical
  let M := Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val))
  intro singular
  obtain ⟨v,nz,kernel⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=M)).mpr singular
  let R : K[X] := ofFn d (fun j : Fin d => v j.rev)
  have Rsum : R = ∑ j : Fin d, monomial j.rev.val (v j) := by
    rw [show R = _ from ofFn_eq_sum_monomial _]
    simpa using (Equiv.sum_comp (Fin.revPerm (n:=d))
      (fun j : Fin d => monomial j.val (v j.rev))).symm
  have Rdeg : R.natDegree < d := ofFn_natDegree_lt hd _
  have Rnz : R ≠ 0 := by
    intro e
    apply nz
    funext j
    have h := congrArg (fun f : K[X] => f.coeff j.rev.val) e
    change (ofFn d (fun k : Fin d => v k.rev)).coeff j.rev.val = (0:K[X]).coeff _ at h
    rw [ofFn_coeff_eq_val_of_lt _ j.rev.isLt] at h
    change v j.rev.rev = 0 at h
    change v j = 0
    simpa only [Fin.rev_rev] using h
  have gap (i : Fin d) : (S*R).coeff (d+i.val)=0 := by
    rw [Rsum,Finset.mul_sum,finsetSum_coeff]
    have row := congrFun kernel i
    change (∑ j : Fin d, S.coeff (i.val+1+j.val)*v j)=0 at row
    rw [← row]
    refine Finset.sum_congr rfl fun j _ => ?_
    have eq : d+i.val=(i.val+1+j.val)+j.rev.val := by
      rw [Fin.val_rev]; have := j.isLt; omega
    rw [eq,coeff_mul_monomial]
  let H : K[X] := ofFn d fun j : Fin d => (S*R).coeff j.val
  have Hdeg : H.natDegree < d := ofFn_natDegree_lt hd _
  have window : X^(d+d) ∣ S*R-H := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [coeff_sub,sub_eq_zero]
    by_cases inside : k < d
    · exact (ofFn_coeff_eq_val_of_lt (fun j : Fin d => (S*R).coeff j.val) inside).symm
    · have i : k-d < d := by omega
      have x := gap ⟨k-d,i⟩
      change (S*R).coeff (d+(k-d))=0 at x
      rwa [show d+(k-d)=k by omega, ← ofFn_coeff_eq_zero_of_ge
        (fun j : Fin d => (S*R).coeff j.val) (Nat.le_of_not_gt inside)] at x
  have cross : X^(d+d) ∣ P*R-Q*H := by
    convert dvd_sub (dvd_mul_of_dvd_right window Q) (dvd_mul_of_dvd_right cert R) using 1 <;> ring
  have small : (P*R-Q*H).natDegree < d+d := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (natDegree_mul_le ..).trans_lt (by omega)
    · exact (natDegree_mul_le ..).trans_lt (by omega)
  have ident : P*R=Q*H := by
    apply sub_eq_zero.mp
    by_contra ne
    have high := natDegree_le_of_dvd cross ne
    rw [natDegree_X_pow] at high
    omega
  have divides : Q ∣ R := cop.symm.dvd_of_dvd_mul_left ⟨H,ident⟩
  exact (not_lt_of_ge (natDegree_le_of_dvd divides Rnz)) (by simpa [hq] using Rdeg)

end BandwidthPade
