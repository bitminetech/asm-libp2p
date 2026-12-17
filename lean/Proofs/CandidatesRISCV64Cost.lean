import Proofs.CandidatesRISCV64Scan
noncomputable section
namespace Libp2p.Candidates.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem scoreCost (q : Request) (i : Nat) : (scoreRoute q i).length ≤ 30 := by
  unfold scoreRoute newKey oldKey
  split <;> split <;> split <;> split <;> decide

theorem timeCost (q : Request) (i : Nat) : (timeRoute q i).length ≤ 33 := by
  have use := scoreCost q i
  rw [timeRoute, List.length_append]
  have n : timePath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem backoffCost (q : Request) (i : Nat) : (backoffRoute q i).length ≤ 35 := by
  have use := scoreCost q i
  have alt := timeCost q i
  rw [backoffRoute, List.length_append]
  have n : backoffPath.length = 2 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem refuseCost (q : Request) (i : Nat) : (refuseRoute q i).length ≤ 39 := by
  have use := backoffCost q i
  rw [refuseRoute, List.length_append]
  have n : refusePath.length = 4 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem memberCost (q : Request) (i : Nat) : (memberRoute q i).length ≤ 45 := by
  have use := refuseCost q i
  rw [memberRoute, List.length_append]
  have n : memberPath.length = 6 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem requireCost (q : Request) (i : Nat) : (requireRoute q i).length ≤ 47 := by
  have use := memberCost q i
  rw [requireRoute, List.length_append]
  have n : requirePath.length = 2 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem outboundCost (q : Request) (i : Nat) : (outboundRoute q i).length ≤ 50 := by
  have use := memberCost q i
  have alt := requireCost q i
  rw [outboundRoute, List.length_append]
  have n : outboundPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem streamCost (q : Request) (i : Nat) : (streamRoute q i).length ≤ 53 := by
  have use := outboundCost q i
  rw [streamRoute, List.length_append]
  have n : streamPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem flagCost (q : Request) (i : Nat) : (flagRoute q i).length ≤ 56 := by
  have use := streamCost q i
  rw [flagRoute, List.length_append]
  have n : flagPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem statusCost (q : Request) (i : Nat) : (statusRoute q i).length ≤ 59 := by
  have use := flagCost q i
  rw [statusRoute, List.length_append]
  have n : statusPath.length = 3 := rfl
  split <;> (try simp only [List.length_nil]) <;> omega

theorem cost (c : Call) :
    (events c).length ≤ 10 + 96 * c.q.count := by
  have bound (i : Nat) : (rounds c i).length ≤ 2 + 96 * i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih =>
      have limit := statusCost c.q i
      rw [rounds, List.length_append]
      unfold visit
      dsimp only
      split <;> simp only [phase,List.length_append,List.length_map,checkPath,emitPath,
        nextPath,List.length_cons,List.length_nil] <;> omega
  have := bound c.q.count
  simp only [events,phase,List.length_append,List.length_map,checkPath,finishPath,
    List.length_cons,List.length_nil]
  omega

end Libp2p.Candidates.RISCV64
