import research.erdos1052.FiveOddBinaryDivisorSieve
import research.erdos1052.FiveOddBinaryLargeOrder
import research.erdos1052.FiveOddFour29179ExpandedCofactors
import research.erdos1052.FiveOddFour29179IntermediateSuppliers
import research.erdos1052.FiveOddFour29179Requires524221
import research.erdos1052.FiveOddFourFifthExponent

/-! The forced 8191 chain must leave a finite list of smaller shifted primes. -/

namespace Erdos1052.ForcedCore

open Erdos1052.DenseSmallSupport (dense_no_seed_period)

private def startPrime (early : Bool) : ℕ := if early then 163819 else 524221

private def largePrimeBound (early : Bool) : ℕ := if early then 18871948799999 else 60390259199999

set_option maxRecDepth 8000 in
/-- A prime in the chain, a cofactor cutoff, and proper divisors for composite shifts. -/
private def largeShiftRows (early : Bool) : List (ℕ × ℕ × List ℕ) :=
  if early then
    [(163819, 115200000, [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
      71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
      137, 139, 149, 167, 173, 181, 193, 227, 229, 233, 239, 241,
      251, 257, 263, 269, 271, 277, 281, 283, 307, 331, 353, 397,
      409, 433, 439, 449, 461, 499, 557, 577, 613, 619, 643, 739,
      743, 751, 787, 881, 883, 911, 947, 1009, 1019, 1109, 1117,
      1223, 1231, 1279, 1297, 1307, 1423, 1481, 1483, 1493, 1619,
      1621, 1667, 1693, 1747, 2113, 2153, 2267, 2341, 2399, 2549,
      2687, 2731, 2957, 4073, 4111, 4139, 4229, 4931, 4973, 5569,
      5641, 5827, 5843, 6359, 7307, 7309, 8009, 8243, 8311, 9341,
      9521, 9623, 10501, 10979, 11119, 12841, 20177, 21577, 23311,
      28289, 28559, 29803, 30697, 32647, 32999, 33409, 40699, 44189,
      44273, 44741, 52627, 59779, 68207, 73693, 101737, 137153,
      149143, 156671, 168851, 223133, 244243, 261977, 266027,
      281419, 358441, 377831, 398543, 459593, 503647, 551489,
      566431, 627901, 631259, 670193, 725099, 935603, 1071227,
      1289333, 1291079, 1611697, 2671901]),
     (524220799, 36001, [7, 11, 13, 17, 23, 29, 31, 61, 71, 89, 101, 109, 113, 179, 419, 617,
      2683, 30133, 72931, 241973, 2549009]),
     (819094999, 23041, [7, 11, 13, 17, 29, 53, 73, 79, 89, 97, 127, 317, 397, 1451, 184879]),
     (1638189997, 11521, [5, 7, 11, 13, 17, 53, 59, 167, 647, 1213, 13477, 141319]),
     (6551449447, 2881, [5, 7, 11, 17, 23, 29, 59, 313, 587, 967, 60443]),
     (13420052479, 1407, [7, 11, 13, 19, 23, 43, 79, 107, 3019, 14243]),
     (16378623619, 1153, [7, 11, 13, 19, 23, 137, 257, 757, 2081]),
     (16381899979, 1153, [7, 11, 17, 23, 107, 167, 599, 1201, 71437, 81937]),
     (20968831999, 901, [7, 11, 13, 19, 29, 37, 53, 419]),
     (26205797791, 721, [7, 11, 19, 23, 37, 41, 83, 1069, 263621]),
     (26834862751, 704, [7, 11, 13, 17, 19, 31, 431]),
     (41619855139, 454, [7, 11, 13, 19, 29, 1301]),
     (41937663997, 451, [5, 7, 13, 19, 47, 191]),
     (51193437499, 369, [7, 11, 19, 41, 34381, 255733]),
     (65526289447, 289, [5, 13, 17, 19, 47]),
     (66591768223, 284, [5, 7, 13, 23, 53, 985433]),
     (104823191167, 181, [5, 7, 11, 31, 3637, 3659]),
     (107359109287, 176, [5, 19, 89, 179, 563, 383627]),
     (214678902007, 88, [5, 13, 23, 101, 347, 40883]),
     (262057977919, 73, [19, 43, 47, 97, 127]),
     (262105157791, 73, [7, 29, 421, 2339]),
     (262110072361, 73, [7, 11, 89, 151]),
     (327572472349, 58, [13, 19, 337, 5573]),
     (382405968079, 50, [7, 13, 17, 89]),
     (409547499499, 47, [11, 5323, 21313, 109321]),
     (419343876199, 46, [11, 59, 71, 527057]),
     (419371397791, 46, [11, 71, 211, 4211]),
     (511934374999, 37, [19, 619, 2870513]),
     (536697255019, 36, [7]),
     (611849548927, 31, [5, 31]),
     (654712462639, 29, [7, 1559, 11633]),
     (670950201919, 29, [7, 19]),
     (670979689339, 29, [7, 17, 37]),
     (819094998499, 24, [7, 401, 809]),
     (819094999999, 24, [29, 97, 4049]),
     (838585529311, 23, [19, 139, 246731]),
     (1047204766549, 19, [7, 11]),
     (1048236826249, 19, [7, 59]),
     (1048436357791, 19, [7, 17]),
     (1048441599949, 19, [11, 43]),
     (1073394510037, 18, [5, 113]),
     (1073394510079, 18, [47, 113]),
     (1073591092879, 18, [7, 663881]),
     (1073603870761, 18, [23, 37]),
     (1078554808579, 18, [11]),
     (1223699097853, 16, [5, 7]),
     (1310524478407, 15, [5, 7]),
     (1310525788939, 15, [17, 191]),
     (1310535290461, 15, [13]),
     (1342005247903, 15, [5, 145501]),
     (1637862361999, 12, [11]),
     (1638110056327, 12, [5, 31]),
     (1638188689447, 12, [5, 839]),
     (1638189999967, 12, [5, 37]),
     (1677375504799, 12, [7, 13]),
     (1677449223349, 12, [7, 43]),
     (1677485591167, 12, [5, 953]),
     (1677506559919, 12, [7]),
     (2047639208599, 10, [11, 29]),
     (2096880578887, 10, [5, 11]),
     (2552562130399, 8, [11]),
     (2620579779199, 8, [7]),
     (2680844202367, 8, [15319]),
     (2683800807679, 8, [806951]),
     (2683869611659, 8, [2677]),
     (2683977732199, 8, [17]),
     (2684010490879, 8, [7]),
     (3276311196019, 6, [8419]),
     (3276314472349, 6, [11]),
     (3329588411119, 6, [17]),
     (3355013119837, 6, []),
     (3988378328749, 5, [19]),
     (4095393090499, 5, [7]),
     (4293578040151, 5, [17]),
     (4293578040319, 5, [186793]),
     (4294415483047, 5, [7]),
     (4294416793279, 5, [7]),
     (5242207990399, 4, [11]),
     (5242207999999, 4, [17]),
     (5366972222761, 4, [11]),
     (5367601615351, 4, [496579]),
     (5367738895681, 4, []),
     (5368020991999, 4, [11]),
     (5496853495807, 4, [59]),
     (6551449446979, 3, [23]),
     (6710026239673, 3, [5]),
     (8190949984999, 3, [97]),
     (8323957922479, 3, [19]),
     (8587152804259, 3, []),
     (8628438468631, 3, [13]),
     (10238687499979, 2, []),
     (10404947075461, 2, []),
     (10482319116799, 2, []),
     (10484282323687, 2, []),
     (10654682915839, 2, []),
     (10733945100379, 2, []),
     (10735477791361, 2, []),
     (10785577573219, 2, []),
     (13102898893999, 2, []),
     (13102898895991, 2, []),
     (13104890935039, 2, []),
     (13105355853361, 2, []),
     (13404220684201, 2, []),
     (13419384098479, 2, []),
     (13419393927619, 2, []),
     (13420052479039, 2, []),
     (16381110392419, 2, []),
     (16381899979999, 2, []),
     (17174305608517, 2, []),
     (17177654068879, 2, [])]
  else
    [(524221, 115200000, [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
      71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
      139, 157, 163, 173, 179, 191, 193, 197, 199, 211, 227, 229,
      239, 251, 257, 263, 271, 277, 283, 293, 307, 311, 347, 353,
      359, 389, 421, 457, 487, 499, 509, 547, 593, 601, 617, 619,
      659, 673, 691, 701, 761, 769, 829, 853, 857, 911, 929, 971,
      997, 1049, 1061, 1093, 1117, 1151, 1193, 1217, 1259, 1297,
      1423, 1447, 1451, 1483, 1489, 1567, 1597, 1619, 1699, 1721,
      1741, 1759, 1777, 1801, 1997, 2557, 3037, 3061, 3329, 3449,
      3457, 3491, 3547, 3557, 3877, 3919, 4007, 4391, 4423, 4663,
      4783, 5023, 5297, 5479, 6367, 6763, 6803, 7919, 9923, 10141,
      11353, 11699, 13913, 15299, 15473, 16193, 18289, 22003, 26203,
      34589, 38873, 39619, 41203, 43201, 46447, 48889, 51217, 56503,
      57383, 64997, 75353, 78017, 93241, 99721, 101833, 102301,
      112261, 137369, 168433, 171583, 182587, 184577, 197689, 219721,
      233911, 236729, 262781, 379499, 390989, 395429, 402343, 428161,
      434947, 472921, 521317, 533249, 560783, 586139, 655717, 770669,
      870151, 1086641, 1096423, 1647797, 2237899, 2405971, 2578729,
      4309309]),
     (419376799, 144001, [5, 7, 11, 13, 17, 23, 43, 61, 97, 163, 181, 191, 239, 251, 283, 337,
      409, 419, 577, 599, 659, 1051, 1451, 6967, 8543, 9907, 446363,
      2568997]),
     (13419009157, 4501, [5, 7, 11, 13, 17, 19, 151, 293, 593, 1871, 250037]),
     (26211049999, 2305, [7, 17, 19, 31, 103, 461, 467, 3271, 3533, 6043, 17569, 56999,
      448793]),
     (33550143919, 1801, [7, 11, 13, 31, 37, 53, 107, 727, 977, 16361]),
     (43142339857, 1400, [5, 7, 11, 17, 23, 71, 2237, 882587, 1139911]),
     (53680230271, 1126, [7, 11, 13, 19, 29, 37, 41, 53, 71, 1307, 4871]),
     (67100287999, 901, [7, 11, 41, 61, 283, 359, 449, 523, 4337]),
     (86284679713, 700, [5, 7, 11, 13, 19, 53, 457711]),
     (107360460799, 563, [7, 11, 13, 17, 73, 139, 6277, 3477517]),
     (134174364949, 451, [7, 17, 19, 23, 179, 1123, 17981, 1486649]),
     (134190091579, 451, [7, 11, 13, 31, 71, 137, 229, 307]),
     (134200575679, 451, [7, 11, 17, 19, 197, 593, 5309, 258787]),
     (209687351557, 289, [5, 7, 11, 13, 29, 61, 397]),
     (209688399499, 289, [7, 11, 13, 17, 179, 241, 966617]),
     (268380183139, 226, [7, 11, 19, 47, 173, 1117, 52901]),
     (274842779647, 220, [5, 7, 13, 71, 3617]),
     (343536699487, 176, [5, 7, 13, 137, 329201]),
     (523770169939, 116, [7, 11, 19, 31, 79, 151]),
     (536802303991, 113, [7, 13, 29, 461, 1427, 5861]),
     (687106949119, 88, [13, 17, 601, 19927, 624467]),
     (1048391674783, 58, [5, 11, 59, 643]),
     (1073520732631, 57, [7, 29, 89, 1667, 347539]),
     (1223699564719, 50, [7, 11, 73, 149]),
     (1717679303671, 36, [7, 277, 11411]),
     (2096842062319, 29, [7, 233]),
     (2147135825059, 29, [7, 11, 137]),
     (2147209210879, 29, [11, 17]),
     (2147209215979, 29, [17, 443, 4283]),
     (2621101854673, 24, [5, 7, 11]),
     (2683797637831, 23, [89, 15173]),
     (2684011519999, 23, [11, 223, 6991]),
     (3267280773439, 19, [7, 17]),
     (3329589681499, 19, [7, 2311]),
     (3354359123749, 19, [7, 11]),
     (3355014391999, 19, [7, 67]),
     (3355014399871, 19, [7, 363277]),
     (3434863742719, 18, [71]),
     (3435533697157, 18, [5, 71]),
     (3451386140197, 18, [5, 11]),
     (4193679930871, 15, [7, 19]),
     (4193767989979, 15, [7, 19]),
     (4193767999999, 15, [7, 1319]),
     (4294082930239, 15, [7, 4238687]),
     (4294418421757, 15, [5, 103]),
     (5241957325477, 12, [5, 260387]),
     (5242105155799, 12, [7, 11]),
     (5367603662779, 12, [7, 11]),
     (5367839562649, 12, [7, 13]),
     (5496845108539, 11, [7, 19]),
     (6709494094579, 10, [17]),
     (8380322719039, 8, [19]),
     (8387368249279, 8, [67]),
     (8628467971399, 7, [19]),
     (10483907311861, 6, [7]),
     (10993701749941, 6, [251]),
     (13069101076477, 5, [11]),
     (13094254248499, 5, [7]),
     (13418987140717, 5, [7]),
     (13419402323749, 5, [37]),
     (13420057567999, 5, [1627]),
     (13740408004657, 5, []),
     (13741434429367, 5, []),
     (16336377656149, 4, [167]),
     (16775071999999, 4, []),
     (17256935942599, 4, [79]),
     (20967816720607, 3, [151]),
     (21309373961599, 3, [23]),
     (21470381102647, 3, [131]),
     (21983127953407, 3, []),
     (21987422371807, 3, [7]),
     (24473991236041, 3, [7]),
     (26840115135499, 3, [11]),
     (27478909941751, 3, [5807467]),
     (27480816009313, 3, [5]),
     (27482868858733, 3, [5]),
     (27484277964799, 3, []),
     (32762213625949, 2, []),
     (32763802015579, 2, []),
     (33547522894999, 2, []),
     (33549724623199, 2, []),
     (33550143999997, 2, []),
     (34355347374079, 2, []),
     (34355347455487, 2, []),
     (34513767042199, 2, []),
     (34513871885599, 2, []),
     (40954765624999, 2, []),
     (41936841246379, 2, []),
     (43966255906813, 2, []),
     (43974844743679, 2, []),
     (52419541801519, 2, []),
     (53273340544219, 2, []),
     (53675952756631, 2, []),
     (53677609294999, 2, []),
     (53679575123749, 2, []),
     (53679961998847, 2, []),
     (53680230271999, 2, []),
     (53680230399199, 2, []),
     (54968555929087, 2, []),
     (54968555929597, 2, [])]

private def chainPrimes (early : Bool) : Finset ℕ := ((largeShiftRows early).map Prod.fst).toFinset

private theorem start_in_chain (early : Bool) : startPrime early∈chainPrimes early := by
  cases early <;> decide +kernel

private def largeShiftRowOK (early : Bool) (vertices : List ℕ) (row : ℕ × ℕ × List ℕ) : Bool :=
  let (q, cutoff, witnesses) := row
  decide (163819≤q ∧ q%6=1 ∧ cutoff≤115200000 ∧ largePrimeBound early≤q*cutoff-1) &&
    (oddFour29179SupportCutoffCofactorList early).all fun k =>
      if k<cutoff ∧ ¬q∣k then
        vertices.contains (q*k-1) || witnesses.any (fun d => decide (1<d ∧ d<q*k-1 ∧ d∣q*k-1))
      else true

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem large_shift_check (early : Bool) :
    (largeShiftRows early).all (largeShiftRowOK early ((largeShiftRows early).map Prod.fst))=true := by
  cases early <;> decide +kernel

private theorem large_shift_rows_checked (early : Bool) :
    ∀ row∈largeShiftRows early,
      163819≤row.1 ∧ row.1%6=1 ∧ row.2.1≤115200000 ∧ largePrimeBound early≤row.1*row.2.1-1 ∧
        ∀ k∈oddFour29179SupportCutoffCofactors early, k<row.2.1 → ¬row.1∣k →
          row.1*k-1∈chainPrimes early ∨
          ∃ d∈row.2.2.toFinset, 1<d ∧ d<row.1*k-1 ∧ d∣row.1*k-1 := by
  rintro ⟨q, cutoff, witnesses⟩ rowMem
  have checked := List.all_eq_true.mp (large_shift_check early) _ rowMem
  obtain ⟨geometry, choices⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨minimum, residue, cap, threshold⟩ : 163819≤q ∧ q%6=1 ∧ cutoff≤115200000 ∧
      largePrimeBound early≤q*cutoff-1 := of_decide_eq_true geometry
  refine ⟨minimum, residue, cap, threshold, ?_⟩
  intro k mem small simple
  have result := List.all_eq_true.mp choices k (mem_oddFour29179SupportCutoffCofactorList.mpr mem)
  rw [if_pos ⟨small, simple⟩] at result
  rcases Bool.or_eq_true_iff.mp result with vertex | divisor
  · exact Or.inl (List.mem_toFinset.mpr (List.contains_iff_mem.mp vertex))
  · obtain ⟨d, hd, wd⟩ := List.any_eq_true.mp divisor
    exact Or.inr ⟨d, List.mem_toFinset.mpr hd, of_decide_eq_true wd⟩

private def cubicObstructions : Finset ℕ :=
  {16378623619, 16381899979, 41619855139, 51193437499, 134190091579, 209688399499, 409547499499,
   523770169939, 670979689339, 819094998499, 1078554808579, 2147135825059, 2147209215979,
   3329589681499, 4095393090499, 4193767989979, 5367603662779, 5496845108539, 6551449446979,
   6709494094579, 10238687499979, 10785577573219, 13094254248499, 13419393927619,
   16381110392419, 41936841246379, 53273340544219}

private def wideResidueObstructions : Finset ℕ :=
  {43142339857, 86284679713, 262110072361, 1048236826249, 1073603870761, 2621101854673,
   5366972222761, 5367738895681, 5367839562649, 6710026239673, 10735477791361, 13105355853361,
   13404220684201, 13740408004657, 24473991236041, 27480816009313}

private def supportCutoffBinaryObstructions : Finset ℕ :=
  oddBinaryDivisorObstructionPrimes ∪ {8587152804259, 26840115135499, 32763802015579}

set_option maxRecDepth 16000 in
private theorem support_cutoff_binary_seeds_blocked {a q : ℕ}
    (sieve : ∀ d, d∣a → d%6=1) (no73 : ¬73∣a) (mem : q∈supportCutoffBinaryObstructions) :
    ¬q∣2^a+1 := by
  rcases Finset.mem_union.mp mem with previous | extra
  · exact five_odd_binary_seed_blocked_by_divisor_sieve sieve no73 previous
  · have excluded {d : ℕ} (bad : d%6≠1) : ¬d∣a := fun h => bad (sieve d h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at extra
    rcases extra with rfl | rfl | rfl
    · exact no_seed_of_odd_prime_in_order (b:=2) (d:=47) (m:=966695126)
        (by norm_num) (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)
    · exact no_seed_of_odd_prime_in_order (b:=2) (d:=692327) (m:=12922658)
        (by norm_num) (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)
    · exact no_seed_of_odd_prime_in_order (b:=2) (d:=1187) (m:=9200730698)
        (by norm_num) (by decide) (excluded (by decide)) (by reduce_mod_char) (by reduce_mod_char; decide)

set_option maxRecDepth 16000 in
private theorem chain_prime_cases (early : Bool) :
    ∀ q∈chainPrimes early,
      q=startPrime early ∨ (q%8=5 ∨ q%8=7) ∨ q∈cubicObstructions ∨
        q∈wideResidueObstructions ∨ q=268380183139 ∨ q=10733945100379 ∨ q∈supportCutoffBinaryObstructions := by
  cases early <;> decide +kernel

private theorem fifth_seed_blocked_of_mod_eight {e q : ℕ} (qp : q.Prime) (q2 : q≠2) (four : 4∣e)
    (residue : q%8≠1) : ¬q∣1+5^e := by
  intro d
  have needed := five_power_order_divisor (b:=5) (v:=2) qp q2
    (by simpa only [Nat.add_comm 1 (5^e)] using d) four
  exact residue (by have := qp.pos; omega)

private def cubicExponent (q : ℕ) : ℕ :=
  if q=13094254248499 then 1454917138722 else
  (q-1)/3

set_option maxRecDepth 16000 in
private theorem cubic_seed_blocked {a q : ℕ} (a3 : ¬3∣a) (mem : q∈cubicObstructions) : ¬q∣2^a+1 := by
  apply no_seed_of_three_in_order (b:=2) (m:=cubicExponent q) a3
  all_goals
    simp only [cubicObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [cubicExponent, if_pos, if_neg] <;> reduce_mod_char <;> decide

private theorem fifth_seed_blocked_by_even_power {p e m : ℕ} (four : e%8=4)
    (negative : ((5:ZMod p)^4)^m= -1) (even : Even m) (different : (1:ZMod p)≠ -1) :
    ¬p∣1+5^e := by
  intro div
  have zero := (ZMod.natCast_eq_zero_iff (1+5^e) p).mpr div
  push_cast at zero
  have flip : (5:ZMod p)^e= -1 := by linear_combination zero
  have odd : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  have flip' : ((5:ZMod p)^4)^(e/4)= -1 := by
    rw [←pow_mul, show 4*(e/4)=e by omega]
    exact flip
  have eq : (((5:ZMod p)^4)^(e/4))^m = (((5:ZMod p)^4)^m)^(e/4) := by
    rw [←pow_mul ((5:ZMod p)^4) (e/4) m, ←pow_mul ((5:ZMod p)^4) m (e/4), Nat.mul_comm (e/4) m]
  rw [flip', even.neg_one_pow, negative, odd.neg_one_pow] at eq
  exact different eq

set_option maxRecDepth 16000 in
private theorem wide_residue_seeds_blocked {a e q : ℕ} (odd : Odd a) (a3 : ¬3∣a) (e3 : ¬3∣e)
    (four : e%8=4) (mem : q∈wideResidueObstructions) : ¬q∣2^a+1 ∧ ¬q∣1+5^e := by
  have even : 2∣e := ⟨e/2, by omega⟩
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  simp only [wideResidueObstructions, Finset.mem_insert, Finset.mem_singleton] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3595194988)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=5392792482) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=21571169928)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=10785584964) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=65527518090)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=6552751809)
        (by decide) (by reduce_mod_char) even (by decide)⟩
  · exact ⟨odd_binary_blocked_by_period (m:=43676534427)
      (by reduce_mod_char) (by decide) (by decide),
      dense_no_seed_period (b:=5) (k:=4) (u:=43676534427)
        (by decide) (by reduce_mod_char) fourDvd (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=268400967690)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=134200483845)
        (by decide) (by reduce_mod_char) even (by decide)⟩
  · exact ⟨no_seed_of_three_in_order (b:=2) (m:=36404192426) a3
      (by reduce_mod_char) (by reduce_mod_char; decide),
      fifth_seed_blocked_by_even_power (m:=327637731834) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_period (m:=670871527845)
      (by reduce_mod_char) (by decide) (by decide),
      dense_no_seed_period (b:=5) (k:=4) (u:=670871527845)
        (by decide) (by reduce_mod_char) fourDvd (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=67096736196)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=33548368098) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=1341959890662)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=2) (u:=74553327259)
        (by decide) (by reduce_mod_char) even (by decide)⟩
  · refine ⟨odd_binary_blocked_by_negative_even_power (m:=559168853306)
      (by reduce_mod_char) (by decide) odd (by decide), ?_⟩
    have blocked : ¬6710026239673∣5^e+1 :=
      no_seed_of_three_in_order (b:=5) (m:=319525059032) e3 (by reduce_mod_char) (by reduce_mod_char; decide)
    simpa only [Nat.add_comm] using blocked
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=383409921120)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=134193472392) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3276338963340)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=4) (u:=273028246945)
        (by decide) (by reduce_mod_char) fourDvd (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=670211034210)
      (by reduce_mod_char) (by decide) odd (by decide),
      dense_no_seed_period (b:=5) (k:=1) (u:=1675527585525)
        (by decide) (by reduce_mod_char) (one_dvd e) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3435102001164)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=1717551000582) four (by reduce_mod_char) (by decide) (by decide)⟩
  · exact ⟨no_seed_of_three_in_order (b:=2) (m:=679833089890) a3
      (by reduce_mod_char) (by reduce_mod_char; decide),
      dense_no_seed_period (b:=5) (k:=1) (u:=1019749634835)
        (by decide) (by reduce_mod_char) (one_dvd e) (by decide)⟩
  · exact ⟨odd_binary_blocked_by_negative_even_power (m:=3435102001164)
      (by reduce_mod_char) (by decide) odd (by decide),
      fifth_seed_blocked_by_even_power (m:=1145034000388) four (by reduce_mod_char) (by decide) (by decide)⟩

private theorem next_after_524221 {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (four : 4∣e) (present : 524221∈P) :
    ∃ r∈P, 524221<r ∧ 524221∣r+1 := by
  obtain ⟨nb, nf⟩ := five_odd_four_29179_intermediate_unseeded (has:=false)
    (prime 524221 present).1 odd a3 four (by decide +kernel)
  exact five_simple_supplier_from_seed_exclusion prime balance present nb nf

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_524221_next_supplier_cases {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (four : 4∣e)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (short : 163819∈P ∨ 262111∈P) (present : 524221∈P) :
    ∃ r∈P, 524221∣r+1 ∧ (r=419376799 ∨ r=13419009157 ∨ r=26211049999 ∨ 43142339857≤r) := by
  obtain ⟨r, hr, _, divides⟩ := next_after_524221 prime balance odd a3 four present
  let alternatives : Finset ℕ := {419376799, 13419009157, 26211049999}
  let witnesses : Finset ℕ := {5, 7, 11, 17, 19, 29, 37, 41, 43, 73, 83, 97, 107, 239, 601, 619,
    829, 1447, 1597, 1801, 5023, 15299, 51217, 75353, 102301}
  have table (early : Bool) : ∀ k∈oddFour29179CofactorsWithShort8191 early, k<82298 → ¬524221∣k →
      524221*k-1∈alternatives ∨ ∃ d∈witnesses, 1<d ∧ d<524221*k-1 ∧ d∣524221*k-1 := by
    cases early <;> decide +kernel
  have cases := five_odd_four_29179_supplier_cases_with_short_8191
    prime balance no2mod3 no313 classified short hr (prime 524221 present).1
    (by decide) (by decide) divides (by decide) (table (decide (163819∈P)))
  exact ⟨r, hr, divides, by simpa [alternatives, or_assoc] using cases⟩

set_option maxRecDepth 16000 in
private theorem chain_forces_large_prime {a e : ℕ} {P : Finset ℕ} {early : Bool}
    (prime : ∀ q∈P,q.Prime ∧ q≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ q∈P,(q+1))=2^(a+1)*5^e*(∏ q∈P,q))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (no313 : ∀ p∈P,¬313∣p+1)
    (four : e%8=4)
    (newSeedBlocked : ∀ q∈chainPrimes early, q=10733945100379 → ¬q∣2^a+1)
    (classified : P.filter (fun p => p<255848) =
      oddFour29179LowSupportWithout131071 ∪ ({163819} : Finset ℕ).filter (fun p => p∈P))
    (has : decide (163819∈P)=early) (short : 163819∈P ∨ 262111∈P)
    (startMem : startPrime early∈P) : ∃ r∈P, largePrimeBound early≤r := by
  have fourDvd : 4∣e := ⟨e/4, by omega⟩
  have e3 := five_odd_four_three_not_dvd_fifth_exponent prime balance four no2mod3
  have next (q : ℕ) (hq : q∈P) (onChain : q∈chainPrimes early) : ∃ r∈P, q<r ∧ q∣r+1 := by
    rcases chain_prime_cases early q onChain with rfl | regular | cubic | high | rfl | rfl | special
    · cases early
      · exact next_after_524221 prime balance odd a3 fourDvd hq
      · obtain ⟨r, hr, dr, cases⟩ := five_odd_four_29179_163819_large_supplier_cases
          prime balance a3 no2mod3 no313 fourDvd classified hq
        have higher : 163819 < r := by omega
        exact ⟨r, hr, higher, dr⟩
    · have aboveTwo : 2<q := by rcases regular with h | h <;> omega
      have notOne : q%8≠1 := by rcases regular with h | h <;> omega
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (odd_binary_blocked_by_mod_eight (prime q hq).1 aboveTwo odd regular)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
    · have notOne : q%8≠1 :=
        (by decide +kernel : ∀ q∈cubicObstructions, q%8≠1) q cubic
      exact five_simple_supplier_from_seed_exclusion prime balance hq (cubic_seed_blocked a3 cubic)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
    · obtain ⟨nb, nf⟩ := wide_residue_seeds_blocked odd a3 e3 four high
      exact five_simple_supplier_from_seed_exclusion prime balance hq nb nf
    · have no103 := five_odd_binary_excludes_103 prime balance odd no2mod3
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (five_odd_binary_seed_excludes_268380183139 no103)
        (fifth_seed_blocked_of_mod_eight (prime _ hq).1 (prime _ hq).2 fourDvd (by decide))
    · exact five_simple_supplier_from_seed_exclusion prime balance hq (newSeedBlocked _ onChain rfl)
        (fifth_seed_blocked_of_mod_eight (prime _ hq).1 (prime _ hq).2 fourDvd (by decide))
    · have sieve := five_odd_binary_divisor_sieve prime balance odd a3 no2mod3
      have no73 := five_odd_binary_excludes_73 prime balance odd no2mod3
      have notOne : q%8≠1 :=
        (by decide +kernel : ∀ q∈supportCutoffBinaryObstructions, q%8≠1) q special
      exact five_simple_supplier_from_seed_exclusion prime balance hq
        (support_cutoff_binary_seeds_blocked sieve no73 special)
        (fifth_seed_blocked_of_mod_eight (prime q hq).1 (prime q hq).2 fourDvd notOne)
  let W := P ∩ chainPrimes early
  have nonempty : W.Nonempty := ⟨startPrime early, Finset.mem_inter.mpr ⟨startMem, start_in_chain early⟩⟩
  let q := W.max' nonempty
  obtain ⟨hq, onChain⟩ := Finset.mem_inter.mp (W.max'_mem nonempty)
  obtain ⟨r, hr, higher, divides⟩ := next q hq onChain
  change q∈((largeShiftRows early).map Prod.fst).toFinset at onChain
  obtain ⟨⟨c, cutoff, witnesses⟩, row, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp onChain)
  dsimp at eq
  subst c
  obtain ⟨minimum, residue, cap, threshold, table⟩ := large_shift_rows_checked early (q, cutoff, witnesses) row
  have cases := five_odd_four_29179_support_cutoff_supplier_cases
    (alternatives:=chainPrimes early) prime balance no2mod3 no313 classified short hr
    (prime q hq).1 minimum residue divides cap (by simpa only [has] using table)
  rcases cases with inside | outside
  · have inW : r∈W := Finset.mem_inter.mpr ⟨hr, inside⟩
    exact (not_le_of_gt higher (Finset.le_max' W r inW)).elim
  · exact ⟨r, hr, threshold.trans outside⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_full_support_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 18871948799999 else 60390259199999)≤r := by
  have classified := five_odd_four_29179_support_up_to_255847_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
    source1459 source2557 source2539 source8191 source19477 absent
  have earlyBound : largePrimeBound true=18871948799999 := by decide +kernel
  have lateBound : largePrimeBound false=60390259199999 := by decide +kernel
  by_cases has : 163819∈P
  · by_cases multiple : 1788990850063∣a
    · obtain ⟨q, hq, bound⟩ := five_odd_binary_seed_index_forces_prime prime balance odd no2mod3 multiple
      exact ⟨q, hq, by rw [if_pos has]; exact (by decide : 18871948799999 ≤ 42935780401513).trans bound⟩
    · have blocked (q : ℕ) (_ : q∈chainPrimes true) (equal : q=10733945100379) : ¬q∣2^a+1 := by
        rw [equal]
        exact five_odd_binary_seed_blocks_10733945100379 multiple
      simpa only [if_pos has, earlyBound] using chain_forces_large_prime (early:=true) prime balance odd a3 no2mod3
        no313 four blocked classified (decide_eq_true has) (Or.inl has) has
  · have startMem := five_odd_four_29179_has_524221_if_131071_163819_absent
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent has
    have short := five_odd_four_29179_8191_uses_one_of_two_short_suppliers
      prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997
      source1459 source2557 source2539 source8191 source19477 absent
    have p262111 := (short.resolve_left (fun h => has h.1)).1
    have blocked (q : ℕ) (mem : q∈chainPrimes false) (equal : q=10733945100379) : ¬q∣2^a+1 := by
      rw [equal] at mem
      exact ((by decide +kernel : 10733945100379∉chainPrimes false) mem).elim
    simpa only [if_neg has, lateBound] using chain_forces_large_prime (early:=false) prime balance odd a3 no2mod3
      no313 four blocked classified (decide_eq_false has) (Or.inr p262111) startMem

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_support_cutoff_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 10733945100379 else 60390259199999)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_full_support_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 10733945100379 else 60390259199999) ≤
      (if 163819∈P then 18871948799999 else 60390259199999) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_long_chain_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 4093836973818 else 13100283314220)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_support_cutoff_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 4093836973818 else 13100283314220) ≤
      (if 163819∈P then 10733945100379 else 60390259199999) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_expanded_prime_bound_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 429441679359 else 1374213898239)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_long_chain_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 429441679359 else 1374213898239) ≤
      (if 163819∈P then 4093836973818 else 13100283314220) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

set_option maxRecDepth 16000 in
theorem five_odd_four_29179_large_prime_if_131071_absent {a e : ℕ} {P : Finset ℕ}
    (prime : ∀ p∈P,p.Prime ∧ p≠2)
    (balance : (2^a+1)*(1+5^e)*(∏ p∈P,(p+1))=2^(a+1)*5^e*(∏ p∈P,p))
    (odd : Odd a) (a3 : ¬3∣a) (no2mod3 : ∀ p∈P,p%3≠2) (minimum : 20≤a) (emin : 284≤e)
    (four : e%8=4) (core : oddFourCore⊆P) (no313 : ∀ p∈P,¬313∣p+1)
    (p997 : 997∈P) (p1459 : 1459∈P)
    (source127 : ∃ p∈P,127∣p+1 ∧ 2539≤p)
    (source997 : ∃ p∈P,∃ k : ℕ, p+1=997*k ∧ k%6=2 ∧ 121633≤p)
    (source1459 : ∃ p∈P,1459∣p+1 ∧ 29179≤p)
    (source2557 : ∃ p∈P,2557∣p+1 ∧ 127849≤p)
    (source2539 : ∃ p∈P,2539∣p+1 ∧ 126949≤p)
    (source8191 : ∃ p∈P,8191∣p+1 ∧ 163819≤p)
    (source19477 : ∃ p∈P,19477∣p+1 ∧ 389539≤p)
    (absent : 131071∉P) : ∃ r∈P, (if 163819∈P then 83825527023 else 268241788815)≤r := by
  obtain ⟨r, hr, bound⟩ := five_odd_four_29179_expanded_prime_bound_if_131071_absent
    prime balance odd a3 no2mod3 minimum emin four core no313 p997 p1459 source127 source997 source1459
    source2557 source2539 source8191 source19477 absent
  have weaker : (if 163819∈P then 83825527023 else 268241788815) ≤
      (if 163819∈P then 429441679359 else 1374213898239) := by
    by_cases h : 163819∈P <;> norm_num [h]
  exact ⟨r, hr, weaker.trans bound⟩

end Erdos1052.ForcedCore
