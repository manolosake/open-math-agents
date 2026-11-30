import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Lean.Util.CollectAxioms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Primer umbral de correlación de un sector fotónico

Barber y Pirandola, arXiv:2610.26783v2, ecuaciones (M5), (O12)–(O15).
Trabajamos sobre ℚ porque las cantidades espectrales son racionales.
-/

open Finset Polynomial
open scoped Polynomial

namespace PhotonThreshold

private def fac (n : ℕ) : ℚ := n.factorial

private theorem fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

private theorem fac_ne_zero (n : ℕ) : fac n ≠ 0 := (fac_pos n).ne'

private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℚ) * fac n := by
  simp [fac, Nat.factorial_succ]

private def invBin (n j : ℕ) : ℚ := 1 / (n.choose j : ℚ)

private theorem bin_pos {n j : ℕ} (h : j ≤ n) : (0 : ℚ) < n.choose j := by
  exact_mod_cast Nat.choose_pos h

private theorem invBin_fac {n j : ℕ} (h : j ≤ n) :
    invBin n j = fac j * fac (n-j) / fac n := by
  have ident : (n.choose j : ℚ) * fac j * fac (n-j) = fac n := by
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  unfold invBin
  apply (div_eq_div_iff (bin_pos h).ne' (fac_ne_zero n)).2
  rw [one_mul, ← ident]
  ring

/-- Regla de Pascal para el inverso del coeficiente binomial. -/
private theorem invBin_pascal (n j : ℕ) (hj : j ≤ n) :
    invBin (n+1) j + invBin (n+1) (j+1) = (n+2 : ℚ) / (n+1) * invBin n j := by
  rw [invBin_fac (show j ≤ n+1 by omega), invBin_fac (show j+1 ≤ n+1 by omega),
    invBin_fac hj, show n+1-j = (n-j)+1 by omega, Nat.add_sub_add_right,
    fac_succ (n-j), fac_succ j, fac_succ n, Nat.cast_sub hj]
  field_simp [fac_ne_zero, show (n:ℚ)+1 ≠ 0 by positivity]
  ring

/-- Suma de los coeficientes del polinomio con peso (-1)^j / binom(n,j). -/
def weightedCoefficients (n : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum (fun j => ((-1 : ℚ)^j * invBin n j) • LinearMap.id)

private theorem weighted_monomial (n j : ℕ) (c : ℚ) :
    weightedCoefficients n (monomial j c) = (-1 : ℚ)^j * invBin n j * c := by
  simp [weightedCoefficients, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

/-- Eliminación exacta de (1-X)^l. Es la versión discreta de la integral beta. -/
private theorem weighted_block (l n j : ℕ) (hj : j ≤ n) (c : ℚ) :
    weightedCoefficients (n+l) ((1-X)^l * monomial j c) =
      ((n:ℚ)+l+1) / (n+1) * ((-1:ℚ)^j * invBin n j * c) := by
  induction l generalizing n j with
  | zero =>
    simp [weighted_monomial, show (n:ℚ)+1 ≠ 0 by positivity]
  | succ l ih =>
    have expand : (1-X)^(l+1) * monomial j c =
        (1-X)^l * monomial j c - (1-X)^l * monomial (j+1) c := by
      rw [pow_succ, mul_assoc, sub_mul, one_mul, X_mul_monomial, mul_sub]
    rw [expand, map_sub, show n+(l+1) = (n+1)+l by omega,
      ih (n+1) j (by omega), ih (n+1) (j+1) (by omega), pow_succ]
    push_cast
    have step := invBin_pascal n j hj
    calc
      _ = ((n:ℚ)+1+l+1) / (n+1+1) * ((-1:ℚ)^j * c) *
          (invBin (n+1) j + invBin (n+1) (j+1)) := by ring
      _ = _ := by
        rw [step]
        have h₁ : (n:ℚ)+1 ≠ 0 := by positivity
        have h₂ : (n:ℚ)+1+1 ≠ 0 := by positivity
        field_simp [h₁,h₂]
        ring

private def altRow (a : ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range (a+1), (a.choose j : ℚ) * ((-1:ℚ)^j * f j)

private theorem altRow_congr {a : ℕ} {f g : ℕ → ℚ}
    (h : ∀ j ≤ a, f j = g j) : altRow a f = altRow a g := by
  unfold altRow
  apply sum_congr rfl
  intro j hj
  rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]

private theorem altRow_succ (a : ℕ) (f : ℕ → ℚ) :
    altRow (a+1) f = altRow a (fun i => f i - f (i+1)) := by
  unfold altRow
  rw [sum_choose_succ_mul (fun i _ => (-1:ℚ)^i * f i), ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

/-- Identidad de Vandermonde alternada, por diferencias finitas de Pascal. -/
private theorem alt_choose (n p a : ℕ) :
    altRow a (fun i => ((n+a-i).choose (p+a) : ℚ)) = n.choose p := by
  induction a with
  | zero => simp [altRow]
  | succ a ih =>
    rw [altRow_succ, ← ih]
    apply altRow_congr
    intro i hi
    rw [show n+(a+1)-i = (n+a-i)+1 by omega,
      show n+(a+1)-(i+1) = n+a-i by omega,
      show p+(a+1) = (p+a)+1 by omega, Nat.choose_succ_succ', Nat.cast_add]
    ring

private theorem altRow_mul (a : ℕ) (f : ℕ → ℚ) (c : ℚ) :
    altRow a (fun j => f j * c) = altRow a f * c := by
  simp [altRow, Finset.sum_mul, mul_assoc]

private theorem bin_times_inv {n b j : ℕ} (hb : b ≤ n) (hj : j ≤ n) :
    (b.choose j : ℚ) * invBin n j =
      ((n-j).choose (n-b) : ℚ) * invBin n b := by
  by_cases hjb : j ≤ b
  · have symm : (n-j).choose (n-b) = (n-j).choose (b-j) :=
      Nat.choose_symm_of_eq_add (by omega)
    have prod : (n.choose b : ℚ) * b.choose j = n.choose j * (↑((n-j).choose (b-j)) : ℚ) := by
      exact_mod_cast Nat.choose_mul hb hjb
    unfold invBin
    rw [symm]
    field_simp [(bin_pos hb).ne', (bin_pos hj).ne']
    simpa [mul_comm] using prod
  · rw [Nat.choose_eq_zero_of_lt (show b < j by omega),
      Nat.choose_eq_zero_of_lt (show n-j < n-b by omega)]
    simp

private theorem alternating_vandermonde (a b t : ℕ) :
    altRow a (fun j => (b.choose j : ℚ) * invBin (a+b+t) j) =
      ((b+t).choose t : ℚ) * invBin (a+b+t) b := by
  calc
    _ = altRow a (fun j => (((b+t+a-j).choose (t+a) : ℚ)) * invBin (a+b+t) b) := by
      apply altRow_congr
      intro j hj
      rw [bin_times_inv (b := b) (n := a+b+t) (j := j) (by omega) (by omega)]
      congr 3 <;> omega
    _ = _ := by rw [altRow_mul, alt_choose]

private noncomputable def basePolynomial (a b : ℕ) : ℚ[X] :=
  ∑ i ∈ range (a+1), monomial i ((a.choose i : ℚ) * b.choose i)

/-- Polinomio generador del artículo, ecuación (O14). -/
noncomputable def sectorPolynomial (m k l : ℕ) : ℚ[X] :=
  (1-X)^l * basePolynomial (m-l) (k-l)

private theorem weighted_base (l a b t : ℕ) :
    weightedCoefficients (a+b+t+l) ((1-X)^l * basePolynomial a b) =
      ((↑(a+b+t) : ℚ)+l+1) / (↑(a+b+t)+1) *
        (((b+t).choose t : ℚ) * invBin (a+b+t) b) := by
  rw [← alternating_vandermonde, altRow, basePolynomial, Finset.mul_sum, map_sum,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have hai : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [weighted_block l (a+b+t) i (by omega)]
  ring

private theorem choose_fac_div {n j : ℕ} (h : j ≤ n) :
    (n.choose j : ℚ) = fac n / (fac j * fac (n-j)) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne_zero _) (fac_ne_zero _))).2
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private theorem weighted_base_factorials (l a b t : ℕ) :
    weightedCoefficients (a+b+t+l) ((1-X)^l * basePolynomial a b) =
      (↑(a+b+t+l+1) : ℚ) * fac (a+t) * fac (b+t) /
        (fac (a+b+t+1) * fac t) := by
  rw [weighted_base, choose_fac_div (show t ≤ b+t by omega),
    invBin_fac (show b ≤ a+b+t by omega), show b+t-t = b by omega,
    show a+b+t-b = a+t by omega, fac_succ]
  push_cast
  field_simp [fac_ne_zero, show (a:ℚ)+b+t+1 ≠ 0 by positivity]
  ring

/-- Valor propio cerrado del complemento. El parámetro t es s-2. -/
def complementClosed (t m k l : ℕ) : ℚ :=
  (↑(t+m+k+1) : ℚ) * fac (t+m) * fac (t+k) /
    (fac (t+m+k+1-l) * fac (t+l))

theorem complement_spectrum (t m k l : ℕ) (hm : l ≤ m) (hk : l ≤ k) :
    weightedCoefficients (t+m+k) (sectorPolynomial m k l) = complementClosed t m k l := by
  simpa only [sectorPolynomial, complementClosed,
    show m-l+(k-l)+(t+l)+l = t+m+k by omega,
    show m-l+(t+l) = t+m by omega, show k-l+(t+l) = t+k by omega,
    show m-l+(k-l)+(t+l)+1 = t+m+k+1-l by omega] using
    weighted_base_factorials l (m-l) (k-l) (t+l)

private theorem closed_pos (t m k l : ℕ) : 0 < complementClosed t m k l := by
  unfold complementClosed
  exact div_pos (mul_pos (mul_pos (by positivity) (fac_pos _)) (fac_pos _))
    (mul_pos (fac_pos _) (fac_pos _))

private theorem closed_comm (t m k l : ℕ) :
    complementClosed t m k l = complementClosed t k m l := by
  unfold complementClosed
  rw [show t+k+m = t+m+k by omega]
  ring

private theorem closed_step (t m k l : ℕ) (hm : l ≤ m) :
    complementClosed t m k (l+1) * (↑(t+l+1) : ℚ) =
      complementClosed t m k l * (↑(t+m+k+1-l) : ℚ) := by
  let d := t+m+k+1-(l+1)
  have hd : t+m+k+1-l = d+1 := by dsimp [d]; omega
  unfold complementClosed
  change _ / (fac d * _) * _ = _
  rw [hd, show t+(l+1) = (t+l)+1 by omega, fac_succ d, fac_succ (t+l)]
  push_cast
  field_simp [fac_ne_zero, show (d:ℚ)+1 ≠ 0 by positivity,
    show (t:ℚ)+l+1 ≠ 0 by positivity]
  ring

private theorem closed_mono {t m k i j : ℕ} (hij : i ≤ j) (hm : j ≤ m) (hk : j ≤ k) :
    complementClosed t m k i ≤ complementClosed t m k j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    by_cases h : i = j+1
    · rw [h]
    · have hjm : j ≤ m := by omega
      apply le_trans (ih (by omega) hjm (by omega))
      apply (le_of_mul_le_mul_right _ (show (0:ℚ) < ↑(t+j+1) by positivity))
      calc
        _ ≤ complementClosed t m k j * (↑(t+m+k+1-j) : ℚ) :=
          mul_le_mul_of_nonneg_left
            (by exact_mod_cast (show t+j+1 ≤ t+m+k+1-j by omega)) (closed_pos ..).le
        _ = _ := (closed_step t m k j hjm).symm

private theorem closed_zero_facs (t m k : ℕ) :
    complementClosed t m k 0 = fac (t+m) * fac (t+k) / (fac (t+m+k) * fac t) := by
  unfold complementClosed
  simp only [Nat.sub_zero, Nat.add_zero, fac_succ (t+m+k), Nat.cast_add, Nat.cast_one]
  field_simp [fac_ne_zero, show (t:ℚ)+m+k+1 ≠ 0 by positivity]
  ring

private theorem closed_zero_ratio (t m k : ℕ) :
    complementClosed t m k 0 = ((t+m).choose m : ℚ) / (t+m+k).choose m := by
  rw [closed_zero_facs, choose_fac_div (show m ≤ t+m by omega),
    choose_fac_div (show m ≤ t+m+k by omega), show t+m-m = t by omega,
    show t+m+k-m = t+k by omega]
  field_simp [fac_ne_zero]
  ring

private theorem closed_last (t m k : ℕ) :
    complementClosed t m k m = ((t:ℚ)+m+k+1)/(t+k+1) := by
  unfold complementClosed
  rw [show t+m+k+1-m = (t+k)+1 by omega, fac_succ (t+k)]
  push_cast
  field_simp [fac_ne_zero, show (t:ℚ)+k+1 ≠ 0 by positivity]
  ring

private theorem closed_one_partner (t m : ℕ) :
    complementClosed t m 1 0 = ((t:ℚ)+1)/(t+m+1) := by
  rw [closed_zero_facs, fac_succ t, fac_succ (t+m)]
  push_cast
  field_simp [fac_ne_zero, show (t:ℚ)+m+1 ≠ 0 by positivity]
  ring

private theorem endpoints (t m k : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) :
    complementClosed t m k m - 1 ≤ 1 - complementClosed t m k 0 := by
  have hzero : complementClosed t m k 0 ≤ complementClosed t m 1 0 := by
    rw [closed_zero_ratio, closed_zero_ratio]
    exact div_le_div_of_nonneg_left (by positivity)
      (bin_pos (by omega)) (by exact_mod_cast Nat.choose_le_choose m (show t+m+1 ≤ t+m+k by omega))
  rw [closed_one_partner] at hzero
  have hfrac : (m:ℚ)/(t+k+1) ≤ (m:ℚ)/(t+m+1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right (add_le_add_left (by exact_mod_cast hmk) _) 1)
  calc
    _ = (m:ℚ)/(t+k+1) := by
      rw [closed_last]
      field_simp [show (t:ℚ)+k+1 ≠ 0 by positivity]
    _ ≤ _ := hfrac
    _ = 1 - ((t:ℚ)+1)/(t+m+1) := by
      field_simp [show (t:ℚ)+m+1 ≠ 0 by positivity]
    _ ≤ _ := by linarith

private theorem abs_ordered (t m k l : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (hl : l ≤ m) :
    |1-complementClosed t m k l| ≤ 1-complementClosed t m k 0 := by
  have hnear := @closed_mono t m k 0 l (Nat.zero_le _) hl (hl.trans hmk)
  have hfar := @closed_mono t m k l m hl (le_refl _) hmk
  have he := endpoints t m k hm hmk
  apply abs_le.mpr
  constructor <;> linarith

/-- Autovalor de la transpuesta parcial de T₁, calculado mediante su complemento. -/
noncomputable def paperEigen (s m k l : ℕ) : ℚ :=
  1 - weightedCoefficients (s-2+m+k) (sectorPolynomial m k l)

/-- Valor cerrado anunciado para la probabilidad del primer umbral. -/
def closedAcceptance (s m k : ℕ) : ℚ :=
  1 - ((s-2+m).choose m : ℚ) / (s-2+m+k).choose m

/-- Desigualdad de (O15) para todos los índices, con igualdad en ℓ = 0. -/
theorem scalar_threshold_one {s m k : ℕ} (_hs : 2 ≤ s) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (∀ l ≤ min m k, |paperEigen s m k l| ≤ closedAcceptance s m k) ∧
      paperEigen s m k 0 = closedAcceptance s m k := by
  unfold paperEigen closedAcceptance
  rw [← closed_zero_ratio]
  constructor
  · intro l hl
    have h := le_min_iff.mp hl
    rw [complement_spectrum _ _ _ _ h.1 h.2]
    by_cases ord : m ≤ k
    · exact abs_ordered _ _ _ _ hm ord h.1
    · rw [closed_comm (s-2) m k l, closed_comm (s-2) m k 0]
      exact abs_ordered _ _ _ _ hk (by omega) h.2
  · rw [complement_spectrum _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)]

private theorem base_coeff (a b j : ℕ) (hj : j ≤ a) :
    (basePolynomial a b).coeff j = (a.choose j : ℚ) * b.choose j := by
  classical
  simp [basePolynomial, Polynomial.coeff_monomial, show j < a+1 by omega, eq_comm]

private theorem sector_bound {m k l : ℕ} (hm : l ≤ m) (hk : l ≤ k) :
    (sectorPolynomial m k l).natDegree ≤ min m k := by
  have hbase : (basePolynomial (m-l) (k-l)).natDegree ≤ min (m-l) (k-l) := by
    unfold basePolynomial
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have him : i ≤ m-l := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hik : i ≤ k-l
    · exact (Polynomial.natDegree_monomial_le _).trans (le_min him hik)
    · simp [Nat.choose_eq_zero_of_lt (show k-l < i by omega)]
  have hone : ((1-X : ℚ[X])^l).natDegree ≤ l := by
    have h : (1-X : ℚ[X]).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (by simp)
    simpa using Polynomial.natDegree_pow_le_of_le l h
  exact (Polynomial.natDegree_mul_le ..).trans <|
    (Nat.add_le_add hone hbase).trans (by omega)

private theorem sector_constant (m k l : ℕ) : (sectorPolynomial m k l).coeff 0 = 1 := by
  rw [sectorPolynomial, Polynomial.mul_coeff_zero, base_coeff _ _ 0 (Nat.zero_le _)]
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- Lado espectral de (O15), h=1. Cada sumando usa j=i+1.
    Los coeficientes de (O14) son b_{ℓ,j}/(j!)² y el factor de (M5)
    multiplicado por (j!)² es (-1)^(j-1)/binom(s+m+k-2,j). -/
noncomputable def publishedEigen (s m k l : ℕ) : ℚ :=
  ∑ i ∈ range (min m k), (-1:ℚ)^i * invBin (s-2+m+k) (i+1) *
    (sectorPolynomial m k l).coeff (i+1)

theorem eigen_as_published {s m k l : ℕ} (hl : l ≤ min m k) :
    paperEigen s m k l = publishedEigen s m k l := by
  classical
  let p := sectorPolynomial m k l
  let n := s-2+m+k
  have hsup : p.support ⊆ range (min m k+1) := by
    intro j hj
    exact mem_range.mpr <| Nat.lt_succ_of_le <|
      (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans
        (sector_bound (le_min_iff.mp hl).1 (le_min_iff.mp hl).2)
  have hs : weightedCoefficients n p =
      ∑ j ∈ range (min m k+1), (-1:ℚ)^j * invBin n j * p.coeff j := by
    change p.sum (fun j c => (-1:ℚ)^j * invBin n j * c) = _
    exact Polynomial.sum_eq_of_subset _ (by simp) hsup
  change 1 - weightedCoefficients n p = _
  rw [hs, sum_range_succ']
  have hzero : p.coeff 0 = 1 := sector_constant ..
  simp only [pow_zero, invBin, Nat.choose_zero_right, Nat.cast_one, div_one, hzero,
    one_mul, mul_one]
  rw [show ∀ z : ℚ, 1-(z+1) = -z by intro z; ring, ← Finset.sum_neg_distrib]
  unfold publishedEigen
  apply sum_congr rfl
  intro i hi
  dsimp [p, n, invBin]
  rw [pow_succ]
  ring

/-- Probabilidad de aceptación en el estado de referencia del artículo.
    Es f₁(1), por el lema M.2 y la ecuación (M6). -/
def alignedAcceptance (s m k : ℕ) : ℚ :=
  ∑ i ∈ range (min m k), (-1:ℚ)^i * invBin (s-2+m+k) (i+1) *
    ((m.choose (i+1) : ℚ) * k.choose (i+1))

theorem aligned_is_component_zero (s m k : ℕ) :
    alignedAcceptance s m k = publishedEigen s m k 0 := by
  unfold alignedAcceptance publishedEigen
  apply sum_congr rfl
  intro i hi
  have h : i+1 ≤ m := (mem_range.mp hi).trans_le (min_le_left ..)
  simp [sectorPolynomial, base_coeff _ _ _ h]

/-- El máximo absoluto de las componentes espectrales finitas de (O15). -/
noncomputable def spectralMaximum (s m k : ℕ) : ℚ :=
  (range (min m k+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
    (fun l => |publishedEigen s m k l|)

/-- Resultado sin hipótesis espectrales: para todos los parámetros admisibles,
    el máximo de la suma publicada es la probabilidad publicada y ésta coincide
    con la expresión binomial cerrada. -/
theorem threshold_one {s m k : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    spectralMaximum s m k = alignedAcceptance s m k ∧
      alignedAcceptance s m k = closedAcceptance s m k := by
  obtain ⟨bound, zero⟩ := scalar_threshold_one hs hm hk
  have hz : publishedEigen s m k 0 = closedAcceptance s m k := by
    rw [← eigen_as_published (Nat.zero_le _)]
    exact zero
  have ha := (aligned_is_component_zero s m k).trans hz
  refine ⟨?_, ha⟩
  rw [ha]
  apply le_antisymm
  · apply Finset.sup'_le
    intro l hl
    have h : l ≤ min m k := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [← eigen_as_published h]
    exact bound l h
  · calc
      _ = publishedEigen s m k 0 := hz.symm
      _ ≤ |publishedEigen s m k 0| := le_abs_self _
      _ ≤ _ := Finset.le_sup' (f := fun l => |publishedEigen s m k l|)
        (mem_range.mpr (Nat.zero_lt_succ _))

/-- Puente con la norma de operador. Se declara explícitamente la entrada
    publicada: autoadjunción y espectro (M5), (M14), (O13)–(O14).
    La igualdad de normas no figura entre las hipótesis. -/
theorem operator_threshold_one {B : Type*} [CStarAlgebra B] [Nontrivial B]
    {s m k : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (op : B) (selfAdjoint : IsSelfAdjoint op)
    (paperSpectrum : spectrum ℂ op =
      {z | ∃ l ≤ min m k, z = (publishedEigen s m k l : ℂ)}) :
    ‖op‖ = (alignedAcceptance s m k : ℝ) ∧
      ‖op‖ = (closedAcceptance s m k : ℝ) := by
  obtain ⟨bound, zero⟩ := scalar_threshold_one hs hm hk
  obtain ⟨_, accept⟩ := threshold_one hs hm hk
  obtain ⟨z, hz, hr⟩ := spectrum.exists_nnnorm_eq_spectralRadius op
  have hnorm : ‖z‖ = ‖op‖ := by
    rw [← selfAdjoint.toReal_spectralRadius_complex_eq_norm, ← hr]
    simp
  rw [paperSpectrum] at hz
  obtain ⟨l, hl, rfl⟩ := hz
  have hi : ‖op‖ ≤ (closedAcceptance s m k : ℝ) := by
    rw [← hnorm, Complex.norm_ratCast, ← eigen_as_published hl]
    exact_mod_cast bound l hl
  have memzero : (publishedEigen s m k 0 : ℂ) ∈ spectrum ℂ op := by
    rw [paperSpectrum]
    exact ⟨0, Nat.zero_le _, rfl⟩
  have low := spectrum.norm_le_norm_of_mem memzero
  rw [Complex.norm_ratCast, ← eigen_as_published (Nat.zero_le _), zero] at low
  have h := le_antisymm hi ((le_abs_self _).trans low)
  exact ⟨by rw [accept]; exact h, h⟩

/-- El ejemplo de dos modos y dos fotones por laboratorio. -/
theorem two_modes_two_photons : spectralMaximum 2 2 2 = 5/6 := by
  obtain ⟨h, a⟩ := threshold_one (s := 2) (m := 2) (k := 2) (by decide) (by decide) (by decide)
  rw [h,a]
  norm_num [closedAcceptance, Nat.choose]

/-- Coeficiente de (M5) en el primer umbral, con n = A-1 e i = j-1. -/
private def originalCoeff (n i : ℕ) : ℚ :=
  (-1:ℚ)^i * fac (n-(i+1)) / (fac i * ((i:ℚ)+1) * fac n)

private theorem originalCoeff_scale {n i : ℕ} (hi : i+1 ≤ n) :
    originalCoeff n i * (fac (i+1))^2 = (-1:ℚ)^i * invBin n (i+1) := by
  rw [invBin_fac hi]
  unfold originalCoeff
  rw [fac_succ]
  field_simp [fac_ne_zero, show (i:ℚ)+1 ≠ 0 by positivity]
  ring

/-- Generador de (O14) con el límite superior q-ℓ del artículo. -/
noncomputable def o14Polynomial (m k l : ℕ) : ℚ[X] :=
  (1-X)^l * ∑ i ∈ range (min m k - l + 1), monomial i
    (((m-l).choose i : ℚ) * (k-l).choose i)

private theorem o14_eq (m k l : ℕ) : o14Polynomial m k l = sectorPolynomial m k l := by
  unfold o14Polynomial sectorPolynomial basePolynomial
  congr 1
  apply Finset.sum_subset
  · exact Finset.range_mono (by omega)
  · intro i hi hnot
    have hlarge : min m k - l + 1 ≤ i := Nat.le_of_not_gt (fun h => hnot (mem_range.mpr h))
    have hsmall := mem_range.mp hi
    simp [Nat.choose_eq_zero_of_lt (show k-l < i by omega)]

/-- Suma de (O15) con c de (M5) y b dado por el coeficiente de (O14). -/
noncomputable def m5Eigen (s m k l : ℕ) : ℚ :=
  ∑ i ∈ range (min m k), originalCoeff (s-2+m+k) i *
    ((fac (i+1))^2 * (o14Polynomial m k l).coeff (i+1))

/-- f₁(1) en (M6), escrita con los dos factoriales descendentes. -/
def m6Probability (s m k : ℕ) : ℚ :=
  ∑ i ∈ range (min m k), originalCoeff (s-2+m+k) i *
    (m.descFactorial (i+1) : ℚ) * (k.descFactorial (i+1) : ℚ)

theorem m5Eigen_eq (s m k l : ℕ) : m5Eigen s m k l = publishedEigen s m k l := by
  unfold m5Eigen publishedEigen
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [o14_eq, ← mul_assoc, originalCoeff_scale (show i+1 ≤ s-2+m+k by omega)]

theorem m6Probability_eq (s m k : ℕ) : m6Probability s m k = alignedAcceptance s m k := by
  have falling (n r : ℕ) : (n.descFactorial r : ℚ) = fac r * (n.choose r : ℚ) := by
    unfold fac
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
  unfold m6Probability alignedAcceptance
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [falling, falling, ← originalCoeff_scale (show i+1 ≤ s-2+m+k by omega)]
  ring

/-- Las sumas originales del artículo dan la misma respuesta en el primer umbral. -/
theorem paper_h1 {s m k : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (range (min m k+1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
      (fun l => |m5Eigen s m k l|) = m6Probability s m k ∧
    m6Probability s m k = 1 - ((s+m-2).choose m : ℚ) / (s+m+k-2).choose m := by
  simp only [m5Eigen_eq, m6Probability_eq]
  simpa only [spectralMaximum, closedAcceptance, show s-2+m = s+m-2 by omega,
    show s+m-2+k = s+m+k-2 by omega] using threshold_one hs hm hk

/-- Los tres autovalores del ejemplo, incluidos sus signos. -/
theorem example_eigenvalues : m5Eigen 2 2 2 0 = 5/6 ∧ m5Eigen 2 2 2 1 = 1/6 ∧
    m5Eigen 2 2 2 2 = -2/3 := by
  have eigen (l : ℕ) (hl : l ≤ 2) : m5Eigen 2 2 2 l = 1 - complementClosed 0 2 2 l := by
    rw [m5Eigen_eq, ← eigen_as_published (by simpa using hl)]
    exact congrArg (1 - ·) (complement_spectrum 0 2 2 l hl hl)
  rw [eigen 0 (by decide), eigen 1 (by decide), eigen 2 (by decide)]
  norm_num [complementClosed, fac, Nat.factorial]

end PhotonThreshold

#print axioms PhotonThreshold.paper_h1
#print axioms PhotonThreshold.operator_threshold_one

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declName in [``PhotonThreshold.paper_h1, ``PhotonThreshold.operator_threshold_one,
      ``PhotonThreshold.two_modes_two_photons, ``PhotonThreshold.example_eigenvalues] do
    let used ← Lean.collectAxioms declName
    let unexpected := used.filter fun name => !(allowed.contains name)
    unless unexpected.isEmpty do
      throwError "Axiomas fuera de la lista fundacional en {declName}: {unexpected.toList}"
