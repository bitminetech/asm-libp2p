import Proofs.GSSendPartialRISCV64Parts
import Proofs.GSSendPartialRISCV64Queue
import Proofs.GSSendPartialRISCV64Emit
import Proofs.GSSendPartialRISCV64CopyRun
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open MsPut.RISCV64 (writeByte)
open GSRpc (code emit encoding emit_append)
theorem send (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (h : Ready c p s t 24 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q)) :
    ∃ u, Segment c.base c.caller t (fillPhase c) u ∧ PublishArgs c p s u := by
  obtain ⟨_,p0,h0⟩ := beginWrite e z h arg off
  obtain ⟨_,_,_,p1,h1⟩ := partsRun e z nz c.q.parts h0 (Delta.refl _ _ _) (startRoom e.valid _) e.inputs.desc
    (fun _ h => h) (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨u,p2,h2⟩ := queueRun e z nz h1
  exact ⟨u,(p0.append p1).append p2,h2⟩

end Libp2p.GSSendPartial.RISCV64
