import Proofs.GSSendSubRISCV64Queue
import Proofs.GSSendSubRISCV64Emit
import Proofs.GSSendSubRISCV64CopyRun
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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
    (h : Ready c p s t 29 (allocated c p s))
    (arg : t.regs.get? .x11 = some c.input) (off : t.regs.get? .x12 = some (place c.q)) :
    ∃ u, Segment c.base c.caller t (fillPhase c) u ∧ PublishArgs c p s u := by
  obtain ⟨a,outer,k,innerRange,dest,extra⟩ := ranges c.state c.q
  obtain ⟨_,p0,h0⟩ := prepareRun e z nz h arg off a
  have st0 := (Delta.refl p c.payload (allocated c p s)).byte (a:=c.origin) a 8
  obtain ⟨_,_,p1,h1⟩ := outerEmit e nz (encoding (inner c.q)) h0 outer
  have st1 := emitDelta st0 (c.origin+1) (code (inner c.q)) outer
  obtain ⟨_,p2,h2⟩ := keyRun e z nz h1 st1 k
  have st2 := st1.byte (a:=c.keyAt) k 18
  obtain ⟨_,_,p3,h3⟩ := innerEmit e nz (encoding (count c.q)) h2 innerRange
  have st3 := emitDelta st2 (c.keyAt+1) (code (count c.q)) innerRange
  obtain ⟨_,p4,h4⟩ := prepareCopyRun e z nz h3 st3
  obtain ⟨u,p5,h5⟩ := copyRun e nz (xs:=c.q.name) h4 st3 e.valid.limit dest
    (fun i hi => ⟨⟨i,hi,rfl⟩,fun _ lt => readName e nz lt i hi⟩)
  have st4 := emitDelta st3 c.nameAt c.q.name dest
  rw [extras,List.length_append] at extra
  obtain ⟨_,p6,h6⟩ := wantRun e z nz (a:=c.nameAt+word c.q.name.length) (t:=u)
    ⟨h5.live,h5.sp,h5.arg,h5.xreg,h5.state,h5.mem⟩ st4 extra.split.1
  have st5 := emitDelta st4 (c.nameAt+word c.q.name.length) (optionBytes 3 (wants c.q)) extra.split.1
  obtain ⟨u7,p7,h7⟩ := sendRun e z nz h6 st5 extra.split.2
  have done : AtOption c p s u7 83
      (c.nameAt+word c.q.name.length+word (optionBytes 3 (wants c.q)).length+word (optionBytes 4 (sends c.q)).length)
      (bytes c p s) := by
    rw [bytes,wire,extras,emit,emit_append,emit,emit_append,emit_append,emit_append]
    exact h7
  obtain ⟨v,p8,h8⟩ := queueRun e z nz done
  refine ⟨v,?_,h8⟩
  simpa only [fillPhase,options,List.append_assoc] using
    (((((((p0.append p1).append p2).append p3).append p4).append p5).append p6).append p7).append p8

end Libp2p.GSSendSub.RISCV64
