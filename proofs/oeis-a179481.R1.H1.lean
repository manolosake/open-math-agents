import OMAReductions.R_oeis_a179481_R1

open OMA.S_oeis_a179481

private theorem oddPart_eq_div (x : ℕ) : oddPart x = x.divMaxPow 2 := by
  unfold oddPart
  rw [Nat.factorization_def x Nat.prime_two]
  calc
    x / 2 ^ padicValNat 2 x =
        (x.divMaxPow 2 * 2 ^ padicValNat 2 x) / 2 ^ padicValNat 2 x :=
      congrArg (fun t : ℕ => t / 2 ^ padicValNat 2 x)
        (Nat.divMaxPow_mul_pow_padicValNat 2 x).symm
    _ = _ := Nat.mul_div_cancel _ (by positivity)

-- Strip factors of two by direct division; the fallback makes this exact for all inputs.
private def strip : ℕ → ℕ → ℕ
  | 0, x => oddPart x
  | m + 1, x =>
    if x = 0 then 0 else if x % 2 = 0 then strip m (x / 2) else x

private theorem strip_eq (m x : ℕ) : strip m x = oddPart x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    by_cases hz : x = 0
    · subst x; simp [strip, oddPart]
    by_cases he : x % 2 = 0
    · simp only [strip, if_neg hz, if_pos he, ih, oddPart_eq_div]
      have h : 2 * (x / 2) = x := by omega
      calc
        (x / 2).divMaxPow 2 = (2 * (x / 2)).divMaxPow 2 :=
          (Nat.divMaxPow_base_mul (p := 2) (by decide) (x / 2)).symm
        _ = x.divMaxPow 2 := congrArg (fun y : ℕ => y.divMaxPow 2) h
    · have hd : ¬ 2 ∣ x := by omega
      simp [strip, hz, he, oddPart, Nat.factorization_eq_zero_of_not_dvd hd]

private def move (n x : ℕ) : ℕ := strip 10 (2 * n - 1 - x)

private theorem move_eq (n x : ℕ) : move n x = f n x := strip_eq 10 _

-- uses note #1016212
-- First-return and least-period lemmas contributed by magnusbjorklof on the problem board.
namespace RecordPeriod

def firstHit {A : Type*} [DecidableEq A] (f : A → A) (z : A) (a : A) : ℕ → Option ℕ
  | 0 => none
  | t + 1 => if f a = z then some 1 else (firstHit f z (f a) t).map Nat.succ

theorem firstHit_spec {A : Type*} [DecidableEq A] (f : A → A) (z a : A) (t k : ℕ)
    (cert : firstHit f z a t = some k) :
    0 < k ∧ f^[k] a = z ∧ ∀ l, 0 < l → l < k → f^[l] a ≠ z := by
  induction t generalizing a k with
  | zero => simp [firstHit] at cert
  | succ t ih =>
    by_cases h : f a = z
    · simp [firstHit, h] at cert
      subst k
      exact ⟨by decide, by simpa using h, by omega⟩
    · cases ret : firstHit f z (f a) t with
      | none => simp [firstHit, h, ret] at cert
      | some r =>
        simp [firstHit, h, ret] at cert
        subst k
        obtain ⟨hr, hz, hmin⟩ := ih (f a) r ret
        refine ⟨by omega, (Function.iterate_succ_apply f r a).trans hz, ?_⟩
        intro l hl hlt
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
        cases l with
        | zero => simpa using h
        | succ l =>
          rw [Function.iterate_succ_apply]
          exact hmin (l+1) (by omega) (by omega)

theorem period_eq_of_firstHit {A : Type*} [DecidableEq A] (f : A → A) (z : A) (t k : ℕ)
    (cert : firstHit f z z t = some k) :
    sInf {j : ℕ | 0 < j ∧ f^[j] z = z} = k := by
  let S := {j : ℕ | 0 < j ∧ f^[j] z = z}
  obtain ⟨hk, hret, hmin⟩ := firstHit_spec f z z t k cert
  have hmem : k ∈ S := ⟨hk, hret⟩
  have hleast := Nat.sInf_mem (show S.Nonempty from ⟨k, hmem⟩)
  apply le_antisymm (Nat.sInf_le hmem)
  exact le_of_not_gt fun hlt => hmin (sInf S) hleast.1 hlt hleast.2

end RecordPeriod

private def closes (n d x : ℕ) : Bool := decide (RecordPeriod.firstHit (move n) 1 x d = some d)

private theorem exact_period (n d : ℕ) (h : closes n d 1 = true) : per n = d := by
  have hret : RecordPeriod.firstHit (move n) 1 1 d = some d := of_decide_eq_true h
  have same : move n = f n := funext (move_eq n)
  rw [same] at hret
  exact RecordPeriod.period_eq_of_firstHit (f n) 1 d d hret

-- Each row gives the period and the position of a previous maximum.
private def rows : Array (ℕ × ℕ) := #[(0,0), (0,0), (1,0), (1,2), (2,2), (1,4), (3,4), (3,6), (2,6), (1,6),
  (5,6), (2,10), (6,10), (5,12), (5,12), (7,12), (2,15), (1,15), (6,15), (9,15),
  (6,19), (3,19), (3,19), (6,19), (12,19), (10,24), (4,24), (13,24), (10,27), (3,27),
  (15,27), (15,30), (2,30), (1,30), (17,30), (10,34), (18,34), (2,36), (10,36), (14,36),
  (20,36), (13,40), (21,40), (2,42), (14,42), (4,42), (6,42), (4,42), (18,42), (11,42),
  (9,42), (25,42), (26,51), (4,52), (27,52), (9,54), (18,54), (5,54), (22,54), (4,54),
  (12,54), (27,54), (10,54), (25,54), (2,54), (1,54), (33,54), (6,66), (18,66), (15,66),
  (35,66), (22,70), (30,70), (3,70), (22,70), (37,70), (6,75), (12,75), (10,75), (13,75),
  (26,75), (12,75), (41,75), (8,82), (42,82), (39,84), (3,84), (43,84), (30,87), (13,87),
  (45,87), (45,90), (30,90), (7,90), (20,90), (10,90), (48,90), (23,96), (6,96), (49,96),
  (50,99), (13,100), (42,100), (3,100), (34,100), (17,100), (53,100), (34,106), (12,106), (6,106),
  (10,106), (12,106), (16,106), (30,106), (57,106), (15,114), (16,114), (14,114), (46,114), (38,114),
  (60,114), (3,120), (41,120), (42,120), (16,120), (17,120), (11,120), (54,120), (2,120), (1,120),
  (16,120), (42,120), (66,120), (9,132), (10,132), (67,132), (68,135), (2,136), (8,136), (19,136),
  (16,136), (17,136), (21,136), (16,136), (30,136), (33,136), (26,136), (73,136), (58,147), (21,147),
  (66,147), (22,147), (50,147), (13,147), (23,147), (50,147), (78,147), (37,156), (4,156), (79,156),
  (70,159), (21,159), (38,159), (13,159), (16,159), (28,159), (5,159), (12,159), (66,159), (6,159),
  (14,159), (2,159), (74,159), (20,159), (87,159), (87,174), (20,174), (19,174), (70,174), (10,174),
  (90,174), (85,180), (29,180), (14,180), (92,180), (30,184), (78,184), (93,184), (50,187), (21,187),
  (95,187), (6,190), (96,190), (28,192), (13,192), (97,192), (44,195), (29,195), (78,195), (11,195),
  (8,195), (45,195), (30,195), (54,195), (90,195), (47,195), (34,195), (86,195), (82,195), (31,195),
  (105,195), (105,210), (70,210), (18,210), (30,210), (28,210), (18,210), (19,210), (16,210), (98,210),
  (34,210), (22,210), (111,210), (22,222), (74,222), (51,222), (10,222), (14,222), (4,222), (13,222),
  (36,222), (115,222), (116,231), (6,232), (117,232), (30,234), (24,234), (17,234), (90,234), (78,234),
  (120,234), (5,240), (34,240), (20,240), (122,240), (35,244), (123,244), (26,246), (32,246), (46,246),
  (39,246), (82,246), (126,246), (19,252), (78,252), (127,252), (2,255), (1,255), (102,255), (114,255),
  (86,255), (57,255), (131,255), (28,262), (18,262), (126,262), (45,262), (11,262), (106,262), (41,262),
  (106,262), (135,262), (90,271), (3,271), (137,271), (28,274), (126,274), (16,274), (16,274), (139,274),
  (42,279), (18,279), (141,279), (3,282), (26,282), (63,282), (27,282), (94,282), (110,282), (33,282),
  (50,282), (122,282), (130,282), (2,282), (147,282), (44,294), (98,294), (31,294), (10,294), (98,294),
  (150,294), (10,300), (17,300), (110,300), (152,300), (38,304), (138,304), (153,304), (10,307), (41,307),
  (155,307), (98,310), (14,310), (125,310), (23,310), (32,310), (18,310), (47,310), (12,310), (42,310),
  (106,310), (9,310), (49,310), (12,310), (162,310), (67,324), (16,324), (163,324), (130,327), (4,327),
  (165,327), (165,330), (10,330), (16,330), (154,330), (36,330), (34,330), (7,330), (90,330), (169,330),
  (22,339), (51,339), (3,339), (15,339), (40,339), (31,339), (51,339), (12,339), (138,339), (14,339),
  (26,339), (175,339), (16,351), (40,351), (150,351), (177,351), (34,355), (26,355), (32,355), (118,355),
  (180,355), (26,360), (14,360), (31,360), (58,360), (121,360), (28,360), (61,360), (44,360), (77,360),
  (67,360), (16,360), (186,360), (33,372), (65,372), (158,372), (188,372), (9,376), (28,376), (189,376),
  (56,379), (85,379), (16,379), (14,379), (174,379), (91,379), (8,379), (193,379), (10,387), (16,387),
  (90,387), (36,387), (126,387), (9,387), (197,387), (130,394), (46,394), (17,394), (28,394), (199,394),
  (94,399), (34,399), (48,399), (66,399), (134,399), (93,399), (67,399), (134,399), (162,399), (29,399),
  (4,399), (205,399), (206,411), (6,412), (207,412), (207,414), (50,414), (84,414), (166,414), (44,414),
  (210,414), (203,420), (15,420), (37,420), (166,420), (23,420), (198,420), (213,420), (16,427), (99,427),
  (215,427), (28,430), (216,430), (37,432), (68,432), (194,432), (62,432), (20,432), (150,432), (219,432),
  (146,439), (24,439), (221,439), (56,442), (222,442), (8,444), (69,444), (206,444), (178,444), (62,444),
  (70,444), (56,444), (22,444), (47,444), (227,444), (150,454), (40,454), (99,454), (28,454), (194,454),
  (72,454), (25,454), (210,454), (43,454), (50,454), (107,454), (66,454), (154,454), (16,454), (52,454),
  (82,454), (235,454), (114,471), (20,471), (237,471), (16,474), (158,474), (15,474), (190,474), (70,474),
  (106,474), (78,474), (85,474), (42,474), (242,474), (32,484), (45,484), (64,484), (30,484), (117,484),
  (58,484), (14,484), (246,484), (49,492), (70,492), (76,492), (248,492), (3,496), (198,496), (77,496),
  (14,496)]
private def row (n : ℕ) : ℕ × ℕ := rows[n]?.getD (0, 0)

private def checkRow (n : ℕ) : Bool :=
  let (period, prior) := row n
  closes n period 1 && decide ((2*n - 1).Prime ∨
    (2 ≤ prior ∧ prior < n ∧ period ≤ (row prior).1))

-- Each small block is checked separately to bound peak kernel memory.
private def rowsOK : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, s => checkRow s && rowsOK k (s + 1)

private theorem joinRows {a b s : ℕ} (left : rowsOK a s = true)
    (right : rowsOK b (s+a) = true) : rowsOK (a+b) s = true := by
  induction a generalizing s with
  | zero => simpa using right
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [rowsOK, Bool.and_eq_true] at left ⊢
    refine ⟨left.1, ih left.2 ?_⟩
    simpa only [Nat.succ_add, Nat.add_succ] using right

private theorem rowOfBlock {count s n : ℕ} (h : rowsOK count s = true)
    (lo : s ≤ n) (hi : n < s+count) : checkRow n = true := by
  induction count generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [rowsOK, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

set_option maxRecDepth 4000 in
private theorem block2 : rowsOK 16 2 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block18 : rowsOK 16 18 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block34 : rowsOK 16 34 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block50 : rowsOK 16 50 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block66 : rowsOK 16 66 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block82 : rowsOK 16 82 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block98 : rowsOK 16 98 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block114 : rowsOK 16 114 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block130 : rowsOK 16 130 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block146 : rowsOK 16 146 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block162 : rowsOK 16 162 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block178 : rowsOK 16 178 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block194 : rowsOK 16 194 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block210 : rowsOK 16 210 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block226 : rowsOK 16 226 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block242 : rowsOK 16 242 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block258 : rowsOK 16 258 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block274 : rowsOK 16 274 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block290 : rowsOK 16 290 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block306 : rowsOK 16 306 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block322 : rowsOK 16 322 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block338 : rowsOK 16 338 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block354 : rowsOK 16 354 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block370 : rowsOK 16 370 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block386 : rowsOK 16 386 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block402 : rowsOK 16 402 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block418 : rowsOK 16 418 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block434 : rowsOK 16 434 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block450 : rowsOK 16 450 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block466 : rowsOK 16 466 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block482 : rowsOK 16 482 = true := by decide +kernel
set_option maxRecDepth 4000 in
private theorem block498 : rowsOK 3 498 = true := by decide +kernel

private theorem allRows : rowsOK 499 2 = true := by
  refine joinRows (b := 483) block2 ?_
  refine joinRows (b := 467) block18 ?_
  refine joinRows (b := 451) block34 ?_
  refine joinRows (b := 435) block50 ?_
  refine joinRows (b := 419) block66 ?_
  refine joinRows (b := 403) block82 ?_
  refine joinRows (b := 387) block98 ?_
  refine joinRows (b := 371) block114 ?_
  refine joinRows (b := 355) block130 ?_
  refine joinRows (b := 339) block146 ?_
  refine joinRows (b := 323) block162 ?_
  refine joinRows (b := 307) block178 ?_
  refine joinRows (b := 291) block194 ?_
  refine joinRows (b := 275) block210 ?_
  refine joinRows (b := 259) block226 ?_
  refine joinRows (b := 243) block242 ?_
  refine joinRows (b := 227) block258 ?_
  refine joinRows (b := 211) block274 ?_
  refine joinRows (b := 195) block290 ?_
  refine joinRows (b := 179) block306 ?_
  refine joinRows (b := 163) block322 ?_
  refine joinRows (b := 147) block338 ?_
  refine joinRows (b := 131) block354 ?_
  refine joinRows (b := 115) block370 ?_
  refine joinRows (b := 99) block386 ?_
  refine joinRows (b := 83) block402 ?_
  refine joinRows (b := 67) block418 ?_
  refine joinRows (b := 51) block434 ?_
  refine joinRows (b := 35) block450 ?_
  refine joinRows (b := 19) block466 ?_
  refine joinRows (b := 3) block482 ?_
  exact block498

private theorem checked (n : Fin 501) (lo : 2 ≤ n.val) : checkRow n = true :=
  rowOfBlock allRows lo n.isLt

private theorem row_sound (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 500) :
    per n = (row n).1 ∧ ((2*n-1).Prime ∨
      (2 ≤ (row n).2 ∧ (row n).2 < n ∧ (row n).1 ≤ (row (row n).2).1)) := by
  have hc : checkRow n = true := checked ⟨n, by omega⟩ lo
  unfold checkRow at hc
  rcases hr : row n with ⟨p, k⟩
  rw [hr] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨exact_period n p hc.1, hc.2⟩

theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := by
  intro n lo hi record
  obtain ⟨hn, hp | ⟨lo', lt', bound⟩⟩ := row_sound n lo hi
  · exact hp
  · have earlier := (row_sound (row n).2 lo' (by omega)).1
    have strict := record (row n).2 lo' lt'
    omega
