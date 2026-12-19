import Requirements.GossipPeerDownRISCV64Equal
import Proofs.GossipPeerDownRISCV64Loop
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row} {plan : Plan}

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

theorem rowBound (h : Nested c plan cell topic row) : rowSteps c plan cell topic row ≤ 1046 := by
  by_cases on : active row
  · by_cases j : joined row
    · have b := (h on j).1
      unfold ChildTrace.bounded at b
      by_cases rel : released row <;>
        simp [rowSteps,testCount,testUsed,advance,on,testJoined,countEvents,
          rel,release,j,prepareLeave,reload] <;> omega
    · by_cases rel : released row <;>
        simp [rowSteps,testCount,testUsed,advance,on,testJoined,countEvents,
          rel,release,j,prepareLeave,reload]
  · simp [rowSteps,testCount,testUsed,advance,on]

theorem stepsBound (rs : List Row) (h : NestedAll c plan cell topic rs) :
    scanSteps c plan cell topic rs ≤ 6 + 1046 * rs.length := by
  induction rs generalizing cell topic with
  | nil => simp [scanSteps,testCount,restore]
  | cons r rs ih =>
    rw [NestedAll] at h
    have := ih h.2
    have cost := rowBound h.1
    rw [scanSteps,List.length_cons,Nat.mul_succ]
    omega

theorem totalBound {xs : DropTrace} (bound : xs.length ≤ 8 * PromiseDropPeer.capacity + 8)
    (h : NestedAll c plan c.a.cell c.a.topic c.a.q.rows) : Bounded c xs plan := by
  have steps := stepsBound _ h
  have init : (lead c).length ≤ 15 := by simp [lead,prologue]
  unfold Bounded
  omega

theorem traffic (c : Call) : Traffic c := by
  constructor
  · simp [Safe,lead,prologue,testCount,advance,restore,event,Call.readable,Call.localWord,Args.input]
  · intro cell topic row occ
    have h1 := Args.containsRow (x:=cell) occ (by simp [rowWord,cellWord])
    have h2 := Args.containsRow (x:=topic) occ (by simp [rowWord,topicWord])
    have h3 := Args.containsRow (x:=topic+8) occ (by simp [rowWord,topicWord])
    have h4 := Args.containsRow (x:=topic+288) occ (by simp [rowWord,topicWord])
    have h5 := Args.containsRow (x:=topic+296) occ (by simp [rowWord,topicWord])
    have h6 := Args.containsRow (x:=topic+312) occ (by simp [rowWord,topicWord])
    simp [Safe,testUsed,testJoined,prepareLeave,reload,countEvents,release,event,Call.readable,
      Call.localWord,h1,h2,h3,h4,h5,h6]
    grind

end Libp2p.GossipPeerDown.RISCV64
