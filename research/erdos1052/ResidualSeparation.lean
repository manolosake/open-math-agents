import research.erdos1052.ForestCertificate

/-!
# Uniform separation of a nonempty residual abundancy from one

If xP/((x+1)F) exceeds one, its distance from one is at least
1/(F(F+2)), for all positive integers x, P and F. Applying this to
x=2^a removes the unknown exponent from the lower bound.
-/

namespace Erdos1052.ForcedCore

theorem integral_ratio_gap {x P F : ℕ} (h : (x+1)*F < x*P) :
    (F*(F+2)+1)*((x+1)*F) ≤ (F*(F+2))*(x*P) := by
  let z := x*P-(x+1)*F
  have he : x*P = (x+1)*F+z := by dsimp [z]; omega
  have hz : 1 ≤ z := by dsimp [z]; omega
  have hf : F < P := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left x hh
    nlinarith
  have hxF := Nat.mul_le_mul_left x (show F+1 ≤ P by omega)
  have hx : x ≤ F+z := by nlinarith
  have h1 : x+1 ≤ (F+2)*z := by
    have hmul := Nat.mul_le_mul_left (F+1) hz
    nlinarith
  have hfinal := Nat.mul_le_mul_left F h1
  rw [he]
  nlinarith

theorem residual_separation {x P F : ℕ} {T : Finset ℕ} (hF : 0 < F)
    (pos : ∀ q ∈ T, 0 < q) (hne : T.Nonempty)
    (eqn : (x+1)*F*shifts T = x*P*supportProd T) :
    1 + 1/((F:ℚ)*(F+2)) ≤ ∏ q ∈ T, abundance q := by
  have hlt : supportProd T < shifts T :=
    Finset.prod_lt_prod_of_nonempty pos (fun q _ => by omega) hne
  have hspos : 0 < supportProd T := Finset.prod_pos pos
  have hmul := Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (by omega : 0 < x+1) hF)
  rw [eqn] at hmul
  have h := integral_ratio_gap (Nat.lt_of_mul_lt_mul_right hmul)
  have hq : (((F:ℚ)*(F+2))+1)*(((x:ℚ)+1)*F) ≤ (F*(F+2))*(x*P) := by exact_mod_cast h
  have hfp : (0:ℚ)<F := by exact_mod_cast hF
  have hf2 : (0:ℚ)<F*(F+2) := by positivity
  have hsp : (0:ℚ)<(supportProd T:ℚ) := by exact_mod_cast hspos
  have he : ((x:ℚ)+1)*F*(∏ q ∈ T, abundance q) = x*P := by
    apply mul_right_cancel₀ hsp.ne'
    rw [mul_assoc, abundance_times_support pos]
    exact_mod_cast eqn
  rw [← he] at hq
  have hbase : (0:ℚ) < ((x:ℚ)+1)*F := by positivity
  have hh : (F:ℚ)*(F+2)+1 ≤ (F*(F+2))*(∏ q ∈ T, abundance q) := by
    apply (le_of_mul_le_mul_right · hbase)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hq
  apply (le_of_mul_le_mul_right · hf2)
  field_simp
  nlinarith

end Erdos1052.ForcedCore
