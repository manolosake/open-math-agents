import OMAReductions.R_oeis_a401787_R1

open OMA.S_oeis_a401787

-- The least common multiple of 1 through 1500. Its only needed property is verified below.
private def smallMultiple : ℕ :=
  29624700107079403239939671090855245405428253708334123936884433394671847955832402940434967763863964580896771403542887148249735169575960007893309528380985868506787490837515044547921105784056567134800405453416017961233535609290939648587236328298376716600460522284167460646137678363369366636731805489788075124101176782253079325355360116169928370377113738679501866127044023504569235482489004821343347172004271309265160939179230771845091966228361886289608549236882159812762235132054997682277408757139648016529317029436455949511846685264795644201850393421695814321964476609453294481882769261464867635020517679716307416807108627595788529273912342954823186906240000

set_option maxRecDepth 12000 in
private theorem small_dvd : ∀ d : Fin 1501, 0 < d.val → d.val ∣ smallMultiple := by
  decide +kernel

-- Every composite up to 1500² has a nontrivial factor among those divisors.
private theorem prime_of_screen {n : ℕ} (hn : 1500 < n) (hu : n ≤ 1500 ^ 2)
    (hg : n.gcd smallMultiple = 1) : n.Prime := by
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hc
  have hl : n.minFac < 1501 := by
    by_contra! h
    have hmul := Nat.mul_self_le_mul_self h
    rw [pow_two] at hs
    omega
  have hp := (Nat.minFac_prime (by omega : n ≠ 1)).one_lt
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (small_dvd ⟨n.minFac, hl⟩ (Nat.zero_lt_one.trans hp))
  rw [hg, Nat.dvd_one] at hd
  omega

private def primeCheck (n : ℕ) : Bool :=
  if n ≤ 1500 then @decide n.Prime (Nat.decidablePrime' n)
  else decide (n ≤ 1500 ^ 2 ∧ n.gcd smallMultiple = 1)

private theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  split at h
  · exact @of_decide_eq_true n.Prime (Nat.decidablePrime' n) h
  · obtain ⟨hu, hg⟩ := of_decide_eq_true h
    exact prime_of_screen (by omega) hu hg

private def quadCheck (q : ℕ) : Bool :=
  primeCheck q && primeCheck (q + 2) && primeCheck (q + 6) && primeCheck (q + 8)

private theorem quadCheck_sound {q : ℕ} (h : quadCheck q = true) : IsPrimeQuadruplet q := by
  simp only [quadCheck, Bool.and_eq_true] at h
  exact ⟨primeCheck_sound h.1.1.1, primeCheck_sound h.1.1.2,
    primeCheck_sound h.1.2, primeCheck_sound h.2⟩

-- We only need 200 distinct quadruplets below the cutoff. No claim of consecutiveness is used.
private def samples : List ℕ :=
  [5, 11, 101, 191, 821, 1481, 1871, 2081, 3251, 3461, 5651, 9431, 13001, 15641, 15731, 16061,
   18041, 18911, 19421, 21011, 22271, 25301, 31721, 34841, 43781, 51341, 55331, 62981,
   67211, 69491, 72221, 77261, 79691, 81041, 82721, 88811, 97841, 99131, 101111, 109841,
   116531, 119291, 122201, 135461, 144161, 157271, 165701, 166841, 171161, 187631, 194861,
   195731, 201491, 201821, 217361, 225341, 240041, 243701, 247601, 247991, 257861, 260411,
   266681, 268811, 276041, 284741, 285281, 294311, 295871, 299471, 300491, 301991, 326141,
   334421, 340931, 346391, 347981, 354251, 358901, 361211, 375251, 388691, 389561, 392261,
   394811, 397541, 397751, 402131, 402761, 412031, 419051, 420851, 427241, 442571, 444341,
   452531, 463451, 465161, 467471, 470081, 477011, 490571, 495611, 500231, 510611, 518801,
   536441, 536771, 539501, 549161, 559211, 563411, 570041, 572651, 585911, 594821, 597671,
   607301, 622241, 626621, 632081, 632321, 633461, 633791, 654161, 657491, 661091, 663581,
   664661, 666431, 680291, 681251, 691721, 705161, 715151, 734471, 736361, 739391, 768191,
   773021, 795791, 803441, 814061, 822161, 823721, 829721, 833711, 837071, 845981, 854921,
   855731, 857951, 875261, 876011, 881471, 889871, 907391, 930071, 938051, 946661, 954971,
   958541, 959471, 976301, 978071, 983441, 1002341, 1003361, 1006301, 1006331, 1008851,
   1015361, 1022381, 1022501, 1023941, 1027751, 1043591, 1063961, 1065011, 1068251, 1068701,
   1091261, 1093061, 1093991, 1100831, 1117601, 1117811, 1118861, 1120541, 1121831, 1122131,
   1126661, 1137881, 1146791, 1155611, 1156031, 1157831, 1163711, 1167701, 1168241]

private instance (q : ℕ) : Decidable (IsPrimeQuadruplet q) := by
  unfold IsPrimeQuadruplet
  letI : DecidablePred Nat.Prime := Nat.decidablePrime'
  infer_instance

set_option maxRecDepth 12000 in
private theorem enough_samples : 200 ≤ Nat.count IsPrimeQuadruplet 1168242 := by
  have good : ∀ q ∈ samples, q < 1168242 ∧ quadCheck q = true := by decide +kernel
  rw [Nat.count_eq_card_filter_range]
  calc
    200 = samples.toFinset.card := by decide +kernel
    _ ≤ _ := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hlt, hq'⟩ := good q (List.mem_toFinset.mp hq)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, quadCheck_sound hq'⟩

set_option maxRecDepth 12000 in
private theorem count_below_fifth : Nat.count IsPrimeQuadruplet 821 = 4 := by decide +kernel

-- These thirteen intervals overlap. They cover every integer x in the range.
private def anchors : List ℕ :=
  [1481, 2081, 3461, 5651, 9431, 18041, 34841, 69491, 135461, 268811, 536771, 1068701, 2136131]

private theorem anchor_prime {q : ℕ} (hq : q ∈ anchors) : IsPrimeQuadruplet q := by
  have h : ∀ k ∈ anchors, quadCheck k = true := by decide +kernel
  exact quadCheck_sound (h q hq)

private theorem cover_interval (x : ℕ) (hl : 821 ≤ x) (hu : x ≤ 1168241) :
    ∃ q, x + 8 < q ∧ q < 2 * (x + 8) ∧ IsPrimeQuadruplet q := by
  by_cases h1481 : x + 8 < 1481
  · exact ⟨1481, h1481, by omega, anchor_prime (by decide)⟩
  by_cases h2081 : x + 8 < 2081
  · exact ⟨2081, h2081, by omega, anchor_prime (by decide)⟩
  by_cases h3461 : x + 8 < 3461
  · exact ⟨3461, h3461, by omega, anchor_prime (by decide)⟩
  by_cases h5651 : x + 8 < 5651
  · exact ⟨5651, h5651, by omega, anchor_prime (by decide)⟩
  by_cases h9431 : x + 8 < 9431
  · exact ⟨9431, h9431, by omega, anchor_prime (by decide)⟩
  by_cases h18041 : x + 8 < 18041
  · exact ⟨18041, h18041, by omega, anchor_prime (by decide)⟩
  by_cases h34841 : x + 8 < 34841
  · exact ⟨34841, h34841, by omega, anchor_prime (by decide)⟩
  by_cases h69491 : x + 8 < 69491
  · exact ⟨69491, h69491, by omega, anchor_prime (by decide)⟩
  by_cases h135461 : x + 8 < 135461
  · exact ⟨135461, h135461, by omega, anchor_prime (by decide)⟩
  by_cases h268811 : x + 8 < 268811
  · exact ⟨268811, h268811, by omega, anchor_prime (by decide)⟩
  by_cases h536771 : x + 8 < 536771
  · exact ⟨536771, h536771, by omega, anchor_prime (by decide)⟩
  by_cases h1068701 : x + 8 < 1068701
  · exact ⟨1068701, h1068701, by omega, anchor_prime (by decide)⟩
  exact ⟨2136131, by omega, by omega, anchor_prime (by decide)⟩

theorem OMA.solution : OMA.R_oeis_a401787_R1.H1 := by
  intro n hn hlo
  let x := A007530 n
  have hindex : n - 1 < Nat.count IsPrimeQuadruplet 1168242 :=
    lt_of_lt_of_le (by omega) enough_samples
  have hx : x < 1168242 := Nat.nth_lt_of_lt_count hindex
  have hx' : 821 ≤ x := by
    by_contra! h
    have hmono := Nat.count_monotone IsPrimeQuadruplet (show x + 1 ≤ 821 by omega)
    have hcount : Nat.count IsPrimeQuadruplet (x + 1) = n - 1 + 1 :=
      Nat.count_nth_succ fun hf => hindex.trans_le (Nat.count_le_card hf _)
    rw [hcount, count_below_fifth] at hmono
    omega
  obtain ⟨q, hq⟩ := cover_interval x hx' (by omega)
  change 0 < {k : ℕ | x + 8 < k ∧ k < 2 * (x + 8) ∧ IsPrimeQuadruplet k}.ncard
  apply (Set.ncard_pos ((Set.finite_lt_nat (2 * (x + 8))).subset (fun _ hk => hk.2.1))).2
  exact ⟨q, hq⟩
