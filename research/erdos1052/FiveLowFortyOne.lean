import research.erdos1052.FiveLowSeedParity
import research.erdos1052.FiveDoubleSeedClearance

/-!
# The only possible binary supplier of 3 in the low even branch is 41

If 5 divides a, the seed 2^10+1 supplies 41. It occupies both slots at 3
and 7. If 5 does not divide a, its valuation in a/2 is zero and the
5-adic parity criterion forces a simple shifted supplier instead.
-/

namespace Erdos1052.ForcedCore

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5)

theorem five_low_forty_one {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    (5 ∣ a → q=41 ∧ q ∣ 2^a+1 ∧ Odd (padicValNat 5 (a/2)) ∧ ¬3 ∣ a ∧
      13∉P ∧ (∀ p ∈ P, 7 ∣ p+1 → p=41) ∧ (∀ p ∈ P, ¬41 ∣ p+1)) ∧
    (¬5 ∣ a → ¬q ∣ 2^a+1 ∧ ∃ p ∈ P, q ∣ p+1) := by
  have parity := five_low_supplier_parity prime five_absent balance low hq qm unique
  have origin := five_low_supplier_origin prime five_absent balance low hq qm unique seed5
  constructor
  · intro five
    have residue : a%20=10 := by omega
    have div41 : 41 ∣ 2^a+1 := by
      rw [Nat.add_comm (2^a) 1]
      exact (show 41 ∣ 1+2^10 by decide).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) residue)
    obtain ⟨_,seed,slot,_,_,_,_,_⟩ := facts prime (hK5 e) balance
    have h41 := seed 41 (by decide) (by decide) (by decide) div41
    have eq := unique 41 h41 (by decide)
    subst q
    have odd := parity.mp div41
    have no30 := five_binary30_incompatible prime balance
    have seven (p : ℕ) (hp : p∈P) (d : 7 ∣ p+1) : p=41 :=
      slot 7 (by decide) (by decide) (by decide) p hp 41 h41 d (by decide)
    exact ⟨rfl,div41,odd,by omega,fun h13 => (by decide : (13:ℕ)≠41) (seven 13 h13 (by decide)),
      seven,(origin.1 odd).2.2⟩
  · intro nf
    have nd : ¬5 ∣ a/2 := by omega
    have zero := padicValNat.eq_zero_of_not_dvd nd
    exact origin.2 (zero ▸ (show Even 0 by decide))

theorem five_low_binary_prime_classes {a e q : ℕ} {P : Finset ℕ}
    (prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (five_absent : 5∉P)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*5^e*(∏ p ∈ P, p))
    (low : a%4=2) (hq : q∈P) (qm : q%3=2) (unique : ∀ p ∈ P, 3 ∣ p+1 → p=q)
    (seed5 : ∀ c : ℕ, c.Prime → c≠2 → c ∣ 1+5^e → c%24=1) :
    ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r=5 ∨ r=41 ∨ r%12=1 := by
  have cases41 := five_low_forty_one prime five_absent balance low hq qm unique seed5
  intro r rp div
  by_cases r5 : r=5
  · exact Or.inl r5
  have r2 : r≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (by omega : a≠0)
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right even).mp div)
  have mem := (facts prime (hK5 e) balance).2.1 r rp r2
    (fun h => r5 (Finset.mem_singleton.mp h)) div
  have r4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even rp r2
    (Nat.even_iff.mpr (by omega : a%2=0)) (by simpa only [Nat.add_comm 1 (2^a)] using div : r ∣ 1+2^a)
  by_cases three : r%3=2
  · have eq := unique r mem (by omega)
    by_cases five : 5 ∣ a
    · exact Or.inr (Or.inl (eq.trans (cases41.1 five).1))
    · exact ((cases41.2 five).1 (eq ▸ div)).elim
  have nz : r%3≠0 := by
    intro z
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have one : r%3=1 := by omega
  have table : ∀ i : Fin 12, i.val%3=1 → i.val%4=1 → i.val=1 := by decide
  exact Or.inr (Or.inr (table ⟨r%12,Nat.mod_lt _ (by decide)⟩
    ((Nat.mod_mod_of_dvd r (by decide : 3∣12)).trans one)
    ((Nat.mod_mod_of_dvd r (by decide : 4∣12)).trans r4)))

private theorem low_odd_divisor_level {a d : ℕ} (low : a%4=2) (odd : Odd d) (dvd : d∣a) :
    a%(2*(2*d))=2*d := by
  obtain ⟨k,hk⟩ := dvd
  have mod4 : (d%4*(k%4))%4=2 := (Nat.mul_mod _ _ 4).symm.trans (hk ▸ low)
  have odm := Nat.odd_iff.mp odd
  have cases4 : d%4=1 ∨ d%4=3 := by omega
  have rem : k%4=2 := by rcases cases4 with o|t <;> simp only [*] at mod4 <;> omega
  have eq : a=2*d+2*(2*d)*(k/4) := by
    calc
      a = d*k := hk
      _ = d*(2+4*(k/4)) := congrArg (d*·) (by omega)
      _ = _ := by ring
  have pos := odd.pos
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : 2*d<2*(2*d))]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 1024 in
theorem five_low_odd_divisor_sieve {a : ℕ} (low : a%4=2)
    (classes : ∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r=5 ∨ r=41 ∨ r%12=1) :
    ∀ d ∈ ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ¬d∣a := by
  have witnesses : ∀ d ∈ ({7,13,17,23,25,31,37,41,43,47,59,61,67,71,73,79,95,97,101,103,107,109,121,127,139,163,181,191,193,199,209,223,251}:Finset ℕ), ∃ r : ℕ, Odd d ∧
      r.Prime ∧ r≠5 ∧ r≠41 ∧ r%12≠1 ∧ r ∣ 1+2^(2*d) := by
    intro d mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨29,by decide,by norm_num,by decide,by decide,by decide,
        ⟨565,by rfl⟩⟩
    · exact ⟨53,by decide,by norm_num,by decide,by decide,by decide,
        ⟨1266205,by rfl⟩⟩
    · exact ⟨137,by decide,by norm_num,by decide,by decide,by decide,
        ⟨125400505,by rfl⟩⟩
    · exact ⟨1013,by decide,by norm_num,by decide,by decide,by decide,
        ⟨69465690205,by rfl⟩⟩
    · exact ⟨101,by decide,by norm_num,by decide,by decide,by decide,
        ⟨11147523830125,by rfl⟩⟩
    · exact ⟨8681,by decide,by norm_num,by decide,by decide,by decide,
        ⟨531239029884505,by rfl⟩⟩
    · exact ⟨149,by decide,by norm_num,by decide,by decide,by decide,
        ⟨126774939137440139965,by rfl⟩⟩
    · exact ⟨10169,by decide,by norm_num,by decide,by decide,by decide,
        ⟨475533806515735735945,by rfl⟩⟩
    · exact ⟨173,by decide,by norm_num,by decide,by decide,by decide,
        ⟨447232673152232758272805,by rfl⟩⟩
    · exact ⟨3761,by decide,by norm_num,by decide,by decide,by decide,
        ⟨5266429308313237011003985,by rfl⟩⟩
    · exact ⟨1181,by decide,by norm_num,by decide,by decide,by decide,
        ⟨281377645170388626778960004293045,by rfl⟩⟩
    · exact ⟨1709,by decide,by norm_num,by decide,by decide,by decide,
        ⟨3111124624423442651618038760164645,by rfl⟩⟩
    · exact ⟨269,by decide,by norm_num,by decide,by decide,by decide,
        ⟨80959373542528110266379088757000615365,by rfl⟩⟩
    · exact ⟨569,by decide,by norm_num,by decide,by decide,by decide,
        ⟨9798218452781468867107081842112636865545,by rfl⟩⟩
    · exact ⟨293,by decide,by norm_num,by decide,by decide,by decide,
        ⟨304447033427039223775231648773356471071405,by rfl⟩⟩
    · exact ⟨317,by decide,by norm_num,by decide,by decide,by decide,
        ⟨1152603814929734162621202549460791024965246485,by rfl⟩⟩
    · exact ⟨761,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2062122777722299856713465644943385813437041867432337225,by rfl⟩⟩
    · exact ⟨389,by decide,by norm_num,by decide,by decide,by decide,
        ⟨64546033268757642815792179158947726643726019994488786765,by rfl⟩⟩
    · exact ⟨809,by decide,by norm_num,by decide,by decide,by decide,
        ⟨7945305534037034736919466463985970840653661279519371249945,by rfl⟩⟩
    · exact ⟨41201,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2496153851425338647962077957084401023310623324727524610065,by rfl⟩⟩
    · exact ⟨857,by decide,by norm_num,by decide,by decide,by decide,
        ⟨30721205270874325174421828379133731714963563419063334671619305,by rfl⟩⟩
    · exact ⟨5669,by decide,by norm_num,by decide,by decide,by decide,
        ⟨74307491034437951453814096090083212078952263468371219794892205,by rfl⟩⟩
    · exact ⟨3389,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2085390457100483127274473296834368268902312064769098799789443731239445,by rfl⟩⟩
    · exact ⟨509,by decide,by norm_num,by decide,by decide,by decide,
        ⟨56872342454477502663836436644738658081173862802377487249242428294652814165,by rfl⟩⟩
    · exact ⟨557,by decide,by norm_num,by decide,by decide,by decide,
        ⟨871933973171332617109273746330125182514545259897728689969395156974373557093899685,by rfl⟩⟩
    · exact ⟨653,by decide,by norm_num,by decide,by decide,by decide,
        ⟨209346355741099916191855113621518124555242097137558617575207753293448793950935674121699193819205,by rfl⟩⟩
    · exact ⟨9413,by decide,by norm_num,by decide,by decide,by decide,
        ⟨997999610230036429571647974838770647987116774209420958549789003094532678259687004552724529219066696284685,by rfl⟩⟩
    · exact ⟨3821,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2577990460376503481567589642773070780232906259517498473432890173007440576517744740343775598984880636011948965605,by rfl⟩⟩
    · exact ⟨773,by decide,by norm_num,by decide,by decide,by decide,
        ⟨203891364535029646635337853040846643234565274362046295823794532492862725855095527096580937929546782099904931385805,by rfl⟩⟩
    · exact ⟨797,by decide,by norm_num,by decide,by decide,by decide,
        ⟨809990551470172079565846666249376372123496170900007375417396284987656092226110788779688002910959169208250681296344885,by rfl⟩⟩
    · exact ⟨6689,by decide,by norm_num,by decide,by decide,by decide,
        ⟨101199179554674026809203360057640535922303243437796975414483535111525120380622337886828188292759523349369621933566141262305,by rfl⟩⟩
    · exact ⟨11597,by decide,by norm_num,by decide,by decide,by decide,
        ⟨15668679923592456897243334653100037387980541534175175913630469069169597484551994553035074819215391169284352022209756357970479469445,by rfl⟩⟩
    · exact ⟨5021,by decide,by norm_num,by decide,by decide,by decide,
        ⟨2607759894758926006782067075743954711982985099416900848024928395216995655371180685029492206593032588847549638819008222273823745505584858038899444405,by rfl⟩⟩
  intro d mem div
  obtain ⟨r,odd,pr,n5,n41,n1,source⟩ := witnesses d mem
  have bi := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2*d) (low_odd_divisor_level low odd div)
  have dv : r ∣ 2^a+1 := by simpa only [Nat.add_comm 1 (2^a)] using source.trans bi
  rcases classes r pr dv with f|f|f
  · exact n5 f
  · exact n41 f
  · exact n1 f

theorem five_low_odd_valuation_one {a : ℕ} (low : a%4=2) (five : 5∣a) (not_square : ¬25∣a) :
    padicValNat 5 (a/2)=1 := by
  have half : a/2≠0 := by omega
  have one : 5^1 ∣ a/2 := by change 5 ∣ a/2; omega
  have two : ¬5^2 ∣ a/2 := by change ¬25 ∣ a/2; omega
  have lo := (Nat.pow_dvd_iff_le_padicValNat Nat.prime_five.ne_one half).mp one
  have hi := mt (Nat.pow_dvd_iff_le_padicValNat Nat.prime_five.ne_one half (k:=2)).mpr two
  omega

end Erdos1052.ForcedCore
