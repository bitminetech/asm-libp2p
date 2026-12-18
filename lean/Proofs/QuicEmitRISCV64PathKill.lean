import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Carry
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_kill (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.kill,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l30 : Live c p s t 30 := f.live e pc
  let m30 := t
  have src30 : m30.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex30 := GSRpc.RISCV64.execute_ori (prepared c.base 30 m30) _ (.Regidx 21) (.Regidx 21) 256 _
    (reg21 _ _ ((prepare_read (by decide)).trans src30)) (put21 _ _)
  let m31 := advanceRegister c.base 30 m30 .x21 (g.flags ||| 256#64)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x21 (g.flags ||| 256#64) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  let m157 := redirect c.base 31 157 m31
  obtain ⟨h31,l157⟩ := jump31 e l31
  have r31 : Recorded c (event c.base 31) m31 m157 := h31.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.kill,g⟩) m157 :=
    r30 (r31 (.done _))
  have regs : registers c m157 (Edge.dst c.q ⟨.kill,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m157,⟨m157,seg,rfl⟩,f.same l157.stable rfl,?_,l157.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m157,m31,m30,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
