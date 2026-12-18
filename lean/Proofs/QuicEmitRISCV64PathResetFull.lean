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

theorem step_resetFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.resetFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l29 : Live c p s t 29 := f.live e pc
  let m29 := t
  have cond : ¬(reset c.q g).fits := ok
  have status : t.regs.get? .x10 = some (QReset.status (reset c.q g)) := ans
  have lhs29 : m29.regs.get? .x10 = some ((QReset.status (reset c.q g))) := by
    simp (disch := decide) only [m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br29 := branch29 e l29 lhs29
  dsimp only at br29
  have test29 : (QReset.status (reset c.q g)) ≠ 0#64 := by simp [QReset.status,QEvent.status,cond]
  erw [if_pos test29] at br29
  let m159 := redirect c.base 29 159 m29
  obtain ⟨h29,l159⟩ := l29.taken (j:=159) e br29
  have r29 : Recorded c (event c.base 29) m29 m159 := h29.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.resetFull,g⟩) m159 :=
    r29 (.done _)
  have regs : registers c m159 (Edge.dst c.q ⟨.resetFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m159,⟨m159,seg,rfl⟩,f.same l159.stable rfl,?_,l159.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m159,m29,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl

end Libp2p.QuicEmit.RISCV64
