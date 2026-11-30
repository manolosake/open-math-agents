import BandwidthPade

namespace BandwidthPade
open Polynomial

/-- A nonsingular shifted Hankel matrix after reduction is a certificate over the rationals. -/
theorem lift_obstruction {d p : ℕ} [Fact p.Prime] (s : ℕ → ℕ)
    (good : (Matrix.of (fun i j : Fin d => (s (i.val+1+j.val) : ZMod p))).det ≠ 0) :
    ∀ r, r<d → ∀ v : Fin r → ℚ, ∃ n<d, (s (n+1+r) : ℚ) ≠
      ∑ j : Fin r, v j*(s (n+1+j.val) : ℚ) := by
  let T : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => (s (i.val+1+j.val):ℤ)
  have nonzero : T.det ≠ 0 := by
    intro zero
    apply good
    have e := (Int.castRingHom (ZMod p)).map_det T
    simpa [T,zero,RingHom.mapMatrix,Matrix.map,Function.comp_def] using e.symm
  apply BandwidthHankel.finite_obstruction (s:=fun n => (s n:ℚ))
  intro zero
  apply nonzero
  have e := (Int.castRingHom ℚ).map_det T
  have rat : (T.det:ℚ)=0 := by
    simpa only [Int.coe_castRingHom] using e.trans (by exact_mod_cast zero)
  exact_mod_cast rat

/-- It suffices to match the observed prefix, followed by a polynomial certificate. -/
theorem from_prefix {d p : ℕ} [Fact p.Prime] (hd : 0<d) (s : ℕ → ℕ) (S P Q : (ZMod p)[X])
    (observed : ∀ i, i<d+d → S.coeff i = s i)
    (hp : P.natDegree<d) (hq : Q.natDegree=d) (cop : IsCoprime P Q)
    (cert : X^(d+d) ∣ S*Q-P) :
    ∀ r, r<d → ∀ v : Fin r → ℚ, ∃ n<d, (s (n+1+r) : ℚ) ≠
      ∑ j : Fin r, v j*(s (n+1+j.val):ℚ) := by
  apply lift_obstruction (p:=p) s
  have eq : Matrix.of (fun i j : Fin d => S.coeff (i.val+1+j.val)) =
    Matrix.of (fun i j : Fin d => (s (i.val+1+j.val):ZMod p)) := by
    ext i j
    exact observed _ (by have := i.isLt; have := j.isLt; omega)
  rw [←eq]
  exact hankel hd S P Q hp hq cop cert

end BandwidthPade
