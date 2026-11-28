import research.erdos1052.FermatTrillionData0
import research.erdos1052.FermatTrillionData1
import research.erdos1052.FermatTrillionData2
import research.erdos1052.FermatTrillionData3
import research.erdos1052.FermatTrillionData4
import research.erdos1052.FermatTrillionData5
import research.erdos1052.FermatTrillionData6
import research.erdos1052.FermatTrillionData7

/-! The certified lookup table and its two undecided cores. -/

namespace Erdos1052.ForcedCore

set_option maxRecDepth 64000
set_option maxHeartbeats 16000000


private def join151875_16630768125 : SeedTree := .fork 16630768125 trillionPart0 trillionPart1

private theorem join151875_16630768125_valid : join151875_16630768125.valid 5 = true :=
  SeedTree.fork_valid trillionPart0_valid trillionPart1_valid

private def join65381193387_145017084375 : SeedTree := .fork 145017084375 trillionPart2 trillionPart3

private theorem join65381193387_145017084375_valid : join65381193387_145017084375.valid 5 = true :=
  SeedTree.fork_valid trillionPart2_valid trillionPart3_valid

private def join151875_145017084375 : SeedTree := .fork 65381193387 join151875_16630768125 join65381193387_145017084375

private theorem join151875_145017084375_valid : join151875_145017084375.valid 5 = true :=
  SeedTree.fork_valid join151875_16630768125_valid join65381193387_145017084375_valid

private def join255606080625_394917980625 : SeedTree := .fork 394917980625 trillionPart4 trillionPart5

private theorem join255606080625_394917980625_valid : join255606080625_394917980625.valid 5 = true :=
  SeedTree.fork_valid trillionPart4_valid trillionPart5_valid

private def join565558959375_768822080625 : SeedTree := .fork 768822080625 trillionPart6 trillionPart7

private theorem join565558959375_768822080625_valid : join565558959375_768822080625.valid 5 = true :=
  SeedTree.fork_valid trillionPart6_valid trillionPart7_valid

private def join255606080625_768822080625 : SeedTree := .fork 565558959375 join255606080625_394917980625 join565558959375_768822080625

private theorem join255606080625_768822080625_valid : join255606080625_768822080625.valid 5 = true :=
  SeedTree.fork_valid join255606080625_394917980625_valid join565558959375_768822080625_valid

def trillionTree : SeedTree := .fork 255606080625 join151875_145017084375 join255606080625_768822080625

theorem trillionTree_valid : trillionTree.valid 5 = true :=
  SeedTree.fork_valid join151875_145017084375_valid join255606080625_768822080625_valid

def permitted (c : ℕ) : Bool :=
  decide (c = 18498526875 ∨ c = 166486741875) || trillionTree.contains c

theorem permitted_cases {c m : ℕ} {S : Finset ℕ} (h : permitted c = true)
    (H : Completion (2^5*(2*m+1)) c S) : c = 18498526875 ∨ c = 166486741875 := by
  simp only [permitted, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with he | ht
  · exact he
  · exact (trillionTree.no_completion trillionTree_valid ht H).elim

end Erdos1052.ForcedCore
