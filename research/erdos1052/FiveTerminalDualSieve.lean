import research.erdos1052.FiveTerminalSeedClasses

/-!
# Explicit odd divisors excluded from both exponents

The witness primes in the tables either violate the seed residue condition
or would compete with 13 as the supplier of 7. All divisibility identities
are checked using explicit quotients.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_two_mod_four)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem binary_witnesses : ∀ d ∈ ({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ), ∃ r : ℕ,
    Odd d ∧ r.Prime ∧ r≠2 ∧ r≠5 ∧ r≠13 ∧
    (r%3=2 ∨ 7∣r+1) ∧ r ∣ 1+2^(2*d) := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨29,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨565,by rfl⟩⟩
  · exact ⟨2113,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨1985,by rfl⟩⟩
  · exact ⟨53,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1266205,by rfl⟩⟩
  · exact ⟨137,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨125400505,by rfl⟩⟩
  · exact ⟨1013,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨69465690205,by rfl⟩⟩
  · exact ⟨8681,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨531239029884505,by rfl⟩⟩
  · exact ⟨149,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨126774939137440139965,by rfl⟩⟩
  · exact ⟨10169,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨475533806515735735945,by rfl⟩⟩
  · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨447232673152232758272805,by rfl⟩⟩
  · exact ⟨3761,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨5266429308313237011003985,by rfl⟩⟩
  · exact ⟨1181,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨281377645170388626778960004293045,by rfl⟩⟩
  · exact ⟨1709,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨3111124624423442651618038760164645,by rfl⟩⟩
  · exact ⟨269,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨80959373542528110266379088757000615365,by rfl⟩⟩
  · exact ⟨569,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨9798218452781468867107081842112636865545,by rfl⟩⟩
  · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨304447033427039223775231648773356471071405,by rfl⟩⟩
  · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1152603814929734162621202549460791024965246485,by rfl⟩⟩
  · exact ⟨389,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨64546033268757642815792179158947726643726019994488786765,by rfl⟩⟩
  · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨7945305534037034736919466463985970840653661279519371249945,by rfl⟩⟩
  · exact ⟨41201,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨2496153851425338647962077957084401023310623324727524610065,by rfl⟩⟩
  · exact ⟨857,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨30721205270874325174421828379133731714963563419063334671619305,by rfl⟩⟩
  · exact ⟨5669,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨74307491034437951453814096090083212078952263468371219794892205,by rfl⟩⟩
  · exact ⟨58309,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨1849453543511337172283319219127039096786921018884945547418313485,by rfl⟩⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem five_witnesses : ∀ d ∈ ({43,61,67,71,73,79,83,97,101,107}:Finset ℕ), ∃ r : ℕ,
    Odd d ∧ r.Prime ∧ r≠2 ∧ r≠5 ∧ r≠13 ∧
    (r%3=2 ∨ 7∣r+1) ∧ r ∣ 1+5^(2*d) := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨7470923162509281745587144978955589356627638284870654861362,by rfl⟩⟩
  · exact ⟨61001,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨308321332652851594686968813553153732645344320721847188474615617784211343277579626,by rfl⟩⟩
  · exact ⟨20369,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨225429564922164101232405964874289222788510105117628105498235620435468968518092592613845354,by rfl⟩⟩
  · exact ⟨853,by decide,by norm_num,by decide,by decide,by decide,Or.inr (by decide),
      ⟨2102769090663265944645221414549932764406489197657608661018812899623602093596602074915471138456642,by rfl⟩⟩
  · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨3826070892354449340406087599426392167318121343007551595241142072054037085831701300987408022831731282,by rfl⟩⟩
  · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨863378884269529445314797899799090676311281263478728664578241006931308583082278071696716155092986976310657778,by rfl⟩⟩
  · exact ⟨4649,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨22996469865280237867416962505067600592086013165025155499780060160554085962461865852187552192379818869857640388474,by rfl⟩⟩
  · exact ⟨25997,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨153199591407898245665738392676819614339260737315134321851933478226926462814272623854972677108914748426836120218305127074655470547458,by rfl⟩⟩
  · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨1923057873257460354494457371378283139861017357454007148671544071319437216945421335347325347072222996587443321864994586565116206264613732714,by rfl⟩⟩
  · exact ⟨25253,by decide,by norm_num,by decide,by decide,by decide,Or.inl (by decide),
      ⟨15040696544188490472376735072366779636828837498309024616924373327254596650924343498250693274892351166345428476597890099567175214834396510493735042,by rfl⟩⟩

set_option maxRecDepth 12000 in
theorem five_terminal_dual_sieve {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (terminal : e%4=2) (hq : q∈P) (qm : q%3=2)
    (only : ∀ p ∈ P, 3∣p+1 → p=q) :
    (∀ d ∈ ({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ), ¬d∣a) ∧
    (∀ d ∈ ({43,61,67,71,73,79,83,97,101,107}:Finset ℕ), ¬d∣e) := by
  obtain ⟨binaryClass,fiveClass⟩ := five_terminal_seed_classes prime five_absent balance low terminal hq qm only
  obtain ⟨_,fromTwo,unique,_,_,_,fromFive,_⟩ := facts prime (hK5 e) balance
  have thirteen := fromFive 13 (by decide) (by decide) (by decide) (five_terminal_seed_thirteen terminal)
  have other {r : ℕ} (rp : r.Prime) (r2 : r≠2) (r5 : r≠5) (r13 : r≠13)
      (bad : r%3=2 ∨ 7∣r+1) : ¬r∣2^a+1 ∧ ¬r∣1+5^e := by
    have r5mem : r ∉ ({5}:Finset ℕ) := fun h => r5 (Finset.mem_singleton.mp h)
    have slot (mem : r∈P) (div : 7∣r+1) : False :=
      r13 (unique 7 (by decide) (by decide) (by decide) r mem 13 thirteen div (by decide))
    constructor
    · intro div
      rcases bad with mod|slot7
      · have spec := (binaryClass r rp div).resolve_left r5
        omega
      · exact slot (fromTwo r rp r2 r5mem div) slot7
    · intro div
      rcases bad with mod|slot7
      · have spec := (fiveClass r rp div).resolve_left r2
        omega
      · exact slot (fromFive r rp r2 r5mem div) slot7
  obtain ⟨three,five,nineteen⟩ := five_terminal_binary_sieve prime balance low terminal
  constructor
  · intro d hd
    have matchD : d=3 ∨ d=5 ∨ d=19 ∨ d∈({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) := by
      have small : d < 114 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hd
        omega
      have check : ∀ i : Fin 114, i.val∈({3,5,7,11,13,17,19,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) →
          i.val=3 ∨ i.val=5 ∨ i.val=19 ∨ i.val∈({7,11,13,17,23,31,37,41,43,47,59,61,67,71,73,79,97,101,103,107,109,113}:Finset ℕ) := by decide +kernel
      exact check ⟨d,small⟩ hd
    rcases matchD with rfl|rfl|rfl|dw
    · exact three
    · exact five
    · exact nineteen
    obtain ⟨r,odd,pr,n2,n5,n13,bad,source⟩ := binary_witnesses d dw
    intro dvd
    have dv := source.trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d)
      (mod_of_dvd_two_mod_four dvd (Nat.odd_iff.mp odd) low))
    rw [Nat.add_comm 1 (2^a)] at dv
    exact (other pr n2 n5 n13 bad).1 dv
  · intro d hd dvd
    obtain ⟨r,odd,pr,n2,n5,n13,bad,source⟩ := five_witnesses d hd
    exact (other pr n2 n5 n13 bad).2 (source.trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2*d)
      (mod_of_dvd_two_mod_four dvd (Nat.odd_iff.mp odd) terminal)))

end Erdos1052.ForcedCore
