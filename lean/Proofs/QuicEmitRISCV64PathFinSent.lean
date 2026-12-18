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

theorem step_finSent (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.finSent,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l130 : Live c p s t 130 := f.live e pc
  let m130 := t
  have cond : bit g.flags 8 ∧ bit g.flags 16 := ok
  have src130 : m130.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex130 := ShellSize.RISCV64.execute_andi (prepared c.base 130 m130) _ (.Regidx 21) (.Regidx 5) 8 _
    (reg21 _ _ ((prepare_read (by decide)).trans src130)) (put5 _ _)
  let m131 := advanceRegister c.base 130 m130 .x5 (g.flags &&& 8#64)
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x5 (g.flags &&& 8#64) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have lhs131 : m131.regs.get? .x5 = some ((g.flags &&& 8#64)) := by
    simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br131 := branch131 e l131 lhs131
  dsimp only at br131
  have test131 : ¬((g.flags &&& 8#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test131] at br131
  let m132 := proceed c.base 131 m131
  obtain ⟨h131,l132⟩ := l131.fall (j:=132) e rfl br131
  have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
  have src132 : m132.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex132 := ShellSize.RISCV64.execute_andi (prepared c.base 132 m132) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src132)) (put5 _ _)
  let m133 := advanceRegister c.base 132 m132 .x5 (g.flags &&& 16#64)
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have lhs133 : m133.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br133 := branch133 e l133 lhs133
  dsimp only at br133
  have test133 : (g.flags &&& 16#64) ≠ 0#64 := by simpa [bit] using cond.2
  erw [if_pos test133] at br133
  let m153 := redirect c.base 133 153 m133
  obtain ⟨h133,l153⟩ := l133.taken (j:=153) e br133
  have r133 : Recorded c (event c.base 133) m133 m153 := h133.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.finSent,g⟩) m153 :=
    r130 (r131 (r132 (r133 (.done _))))
  have regs : registers c m153 (Edge.dst c.q ⟨.finSent,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m153,⟨m153,seg,rfl⟩,f.same l153.stable rfl,?_,l153.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m153,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl

end Libp2p.QuicEmit.RISCV64
