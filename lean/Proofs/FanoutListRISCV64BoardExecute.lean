import Requirements.CandidatesRISCV64Equal
import Proofs.FanoutListRISCV64BoardDone
noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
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

variable {xs : List Index} {k l : Nat} {v : Index}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

variable {i j : Nat}

theorem execute (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Segment c.base c.caller s (events c) t ∧ Stable p s t ∧
      t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
      Output c p s t ∧ Footprint c p s t := by
  obtain ⟨v,head,h,d⟩ := scan e (Nat.le_refl c.q.count)
  obtain ⟨u,check,hu,du⟩ := checkOther e h d (by simp [BitVec.lt_def])
  obtain ⟨t,tail,⟨st,pc,zero⟩,ft,items,count⟩ := doneRun e hu du
  have run : Segment c.base c.caller s (events c) t := head.append (check.append tail)
  exact ⟨t,⟨_,run,pc⟩,run,st,pc,zero,⟨count,items,ft⟩,ft⟩

end Libp2p.Candidates.RISCV64.OnBoard
