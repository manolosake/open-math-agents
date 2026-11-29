import research.erdos1052.FiveKernelProfile
import research.erdos1052.WindowNumerics

/-!
# A finite weight certificate for the terminal-13, large-source case

The construction follows @MacChan1203's desk note 222744. We use a cutoff
of 2000 and allow every large candidate root, which reduces the primality
checks to small integers. The total includes the two seed upper bounds,
the unique source of three, and a geometric correction for the omitted
root indices. The connection to the unitary-perfect hypotheses is a
separate proof obligation.
-/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

def fiveLargeSourcePermitted (p : ℕ) : Bool :=
  decide (p=3 ∨ p%3=1 ∨ 5000≤p) && permittedParent 1 ∅ p &&
    decide (p≤41 ∨ ¬41 ∣ p) && decide (p≤43 ∨ ¬43 ∣ p)

def fiveLargeSourceRows : List ParentWeight :=
[
  ⟨3, 833, (5001/4999 : ℚ)⟩,
  ⟨7, 142, (14/13 : ℚ)⟩,
  ⟨13, 0, (1/1 : ℚ)⟩,
  ⟨19, 52, (266/255 : ℚ)⟩,
  ⟨31, 32, (372/365 : ℚ)⟩,
  ⟨37, 27, (259/255 : ℚ)⟩,
  ⟨43, 23, (301/300 : ℚ)⟩,
  ⟨61, 16, (366/365 : ℚ)⟩,
  ⟨67, 14, (469/468 : ℚ)⟩,
  ⟨73, 13, (511/510 : ℚ)⟩,
  ⟨79, 12, (1264/1251 : ℚ)⟩,
  ⟨97, 10, (776/771 : ℚ)⟩,
  ⟨103, 9, (1648/1645 : ℚ)⟩,
  ⟨109, 9, (1090/1089 : ℚ)⟩,
  ⟨127, 7, (889/888 : ℚ)⟩,
  ⟨139, 7, (1112/1107 : ℚ)⟩,
  ⟨151, 6, (1057/1056 : ℚ)⟩,
  ⟨157, 6, (1256/1251 : ℚ)⟩,
  ⟨163, 6, (652/651 : ℚ)⟩,
  ⟨181, 5, (724/723 : ℚ)⟩,
  ⟨193, 5, (772/771 : ℚ)⟩,
  ⟨199, 5, (597/595 : ℚ)⟩,
  ⟨211, 4, (633/631 : ℚ)⟩,
  ⟨223, 4, (892/891 : ℚ)⟩,
  ⟨229, 4, (687/685 : ℚ)⟩,
  ⟨241, 4, (1205/1204 : ℚ)⟩,
  ⟨271, 3, (1084/1081 : ℚ)⟩,
  ⟨277, 3, (1108/1107 : ℚ)⟩,
  ⟨283, 3, (1132/1131 : ℚ)⟩,
  ⟨307, 3, (1228/1225 : ℚ)⟩,
  ⟨313, 3, (1252/1251 : ℚ)⟩,
  ⟨337, 2, (1348/1345 : ℚ)⟩,
  ⟨349, 2, (1047/1046 : ℚ)⟩,
  ⟨367, 2, (1468/1465 : ℚ)⟩,
  ⟨373, 2, (1119/1118 : ℚ)⟩,
  ⟨379, 2, (1516/1513 : ℚ)⟩,
  ⟨397, 2, (1191/1190 : ℚ)⟩,
  ⟨409, 2, (1227/1226 : ℚ)⟩,
  ⟨421, 2, (1263/1262 : ℚ)⟩,
  ⟨433, 2, (1299/1298 : ℚ)⟩,
  ⟨457, 2, (1371/1370 : ℚ)⟩,
  ⟨463, 2, (1389/1388 : ℚ)⟩,
  ⟨487, 2, (1461/1460 : ℚ)⟩,
  ⟨523, 1, (1046/1045 : ℚ)⟩,
  ⟨541, 1, (1082/1081 : ℚ)⟩,
  ⟨571, 1, (1142/1141 : ℚ)⟩,
  ⟨613, 1, (1226/1225 : ℚ)⟩,
  ⟨631, 1, (1262/1261 : ℚ)⟩,
  ⟨643, 1, (1286/1285 : ℚ)⟩,
  ⟨673, 1, (1346/1345 : ℚ)⟩,
  ⟨709, 1, (1418/1417 : ℚ)⟩,
  ⟨733, 1, (1466/1465 : ℚ)⟩,
  ⟨739, 1, (1478/1477 : ℚ)⟩,
  ⟨751, 1, (1502/1501 : ℚ)⟩,
  ⟨757, 1, (1514/1513 : ℚ)⟩,
  ⟨769, 1, (1538/1537 : ℚ)⟩,
  ⟨787, 1, (1574/1573 : ℚ)⟩,
  ⟨823, 1, (1646/1645 : ℚ)⟩,
  ⟨853, 1, (1706/1705 : ℚ)⟩,
  ⟨859, 1, (1718/1717 : ℚ)⟩,
  ⟨883, 1, (1766/1765 : ℚ)⟩,
  ⟨907, 1, (1814/1813 : ℚ)⟩,
  ⟨919, 1, (1838/1837 : ℚ)⟩,
  ⟨991, 1, (1982/1981 : ℚ)⟩
]

theorem five_large_source_profile_checked :
    fiveProfileOK fiveLargeSourcePermitted fiveLargeSourceRows = true := by
  decide +kernel

def fiveRootFactor (i j : ℕ) : ℚ :=
  let p := 2^i*5^j-1
  if Odd (i+j) then
    if p≤2000 then
      if p.Prime then abundance p*profileWeight fiveLargeSourceRows p else 1
    else terminalFactor p
  else 1

def fiveRootRectangle : ℚ :=
  ∏ i ∈ Finset.Icc 1 14, ∏ j ∈ Finset.range 7, fiveRootFactor i j

def fiveRootTailLoss : ℚ := 4*(5/(4*(2:ℚ)^14)+1/(4*(5:ℚ)^6))

theorem five_large_source_numeric_gap :
    (4/3 : ℚ)*(5001/4999)*(1+1/(2:ℚ)^20)*(1+1/(5:ℚ)^41)*
      fiveRootRectangle/(1-fiveRootTailLoss) < 2 := by
  decide +kernel

end Erdos1052.ForcedCore
