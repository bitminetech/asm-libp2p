import Proofs.GSSendMsgRISCV64DataRun
import Proofs.GSSendMsgRISCV64Queue
import Proofs.GSSendMsgRISCV64Emit
import Proofs.GSSendMsgRISCV64CopyRun
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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
  obtain ⟨a,outer,data,k,innerRange,dest⟩ := ranges c.state c.q
  obtain ⟨_,p0,h0⟩ := prepareRun e z nz h arg off a
  have st0 := (Delta.refl p c.payload (allocated c p s)).byte (a:=c.origin) a 18
  obtain ⟨_,_,p1,h1⟩ := outerEmit e nz (encoding (inner c.q)) h0 outer
  have st1 := emitDelta st0 (c.origin+1) (code (inner c.q)) outer
  obtain ⟨_,pa,ha⟩ := prepareDataRun e z nz h1 st1
  obtain ⟨_,pb,hb⟩ := dataRun e nz (xs:=c.q.content) ha st1 e.valid.dataLimit data
    (fun i hi => ⟨.inr ⟨i,hi,rfl⟩,fun _ lt => readData e nz lt i hi⟩)
  have stData := emitDelta st1 c.dataAt c.q.content data
  obtain ⟨_,p2,h2⟩ := keyRun e z nz hb stData k
  have st2 := stData.byte (a:=c.keyAt) k 34
  obtain ⟨_,_,p3,h3⟩ := innerEmit e nz (encoding (count c.q)) h2 innerRange
  have st3 := emitDelta st2 (c.keyAt+1) (code (count c.q)) innerRange
  obtain ⟨_,p4,h4⟩ := prepareCopyRun e z nz h3 st3
  obtain ⟨u,b,p5,h5⟩ := copyRun e nz (xs:=c.q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨.inl ⟨i,hi,rfl⟩,fun _ lt => readName e nz lt i hi⟩)
  have endCopy : Queued c p s u b (bytes c p s) := by
    rw [bytes,wire,emit,emit_append,emit_append,emit,emit_append]
    exact h5
  obtain ⟨v,p6,h6⟩ := queueRun e z nz endCopy
  exact ⟨v,(((((((p0.append p1).append pa).append pb).append p2).append p3).append p4).append p5).append p6,h6⟩

end Libp2p.GSSendMsg.RISCV64
