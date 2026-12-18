import Proofs.GSRpcRISCV64Shifts
import Proofs.MplexEmitRISCV64Words
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_both (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.both,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l80 : Live c p s t 80 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m80 := t
  have cond : bit g.flags 64 ∧ bit g.flags 16 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have src80 : m80.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex80 := ShellSize.RISCV64.execute_andi (prepared c.base 80 m80) _ (.Regidx 21) (.Regidx 5) 64 _
    (reg21 _ _ ((prepare_read (by decide)).trans src80)) (put5 _ _)
  let m81 := advanceRegister c.base 80 m80 .x5 (g.flags &&& 64#64)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x5 (g.flags &&& 64#64) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have lhs81 : m81.regs.get? .x5 = some ((g.flags &&& 64#64)) := by
    simp (disch := decide) only [m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br81 := branch81 e l81 lhs81
  dsimp only at br81
  have test81 : ¬((g.flags &&& 64#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test81] at br81
  let m82 := proceed c.base 81 m81
  obtain ⟨h81,l82⟩ := l81.fall (j:=82) e rfl br81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have src82 : m82.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex82 := ShellSize.RISCV64.execute_andi (prepared c.base 82 m82) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src82)) (put5 _ _)
  let m83 := advanceRegister c.base 82 m82 .x5 (g.flags &&& 16#64)
  obtain ⟨h82,l83⟩ := l82.writeReg (j:=83) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex82
  have r82 : Recorded c (event c.base 82) m82 m83 := h82.recorded rfl
  have lhs83 : m83.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br83 := branch83 e l83 lhs83
  dsimp only at br83
  have test83 : ¬((g.flags &&& 16#64) = 0#64) := by simpa [bit] using cond.2
  erw [if_neg test83] at br83
  let m84 := proceed c.base 83 m83
  obtain ⟨h83,l84⟩ := l83.fall (j:=84) e rfl br83
  have r83 : Recorded c (event c.base 83) m83 m84 := h83.recorded rfl
  have src84 : m84.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex84 := GSRpc.RISCV64.execute_ori (prepared c.base 84 m84) _ (.Regidx 21) (.Regidx 21) 256 _
    (reg21 _ _ ((prepare_read (by decide)).trans src84)) (put21 _ _)
  let m85 := advanceRegister c.base 84 m84 .x21 (g.flags ||| 256#64)
  obtain ⟨h84,l85⟩ := l84.writeReg (j:=85) e .x21 (g.flags ||| 256#64) rfl (by decide) rfl ex84
  have r84 : Recorded c (event c.base 84) m84 m85 := h84.recorded rfl
  let m149 := redirect c.base 85 149 m85
  obtain ⟨h85,l149⟩ := jump85 e l85
  have r85 : Recorded c (event c.base 85) m85 m149 := h85.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.both,g⟩) m149 :=
    r80 (r81 (r82 (r83 (r84 (r85 (.done _))))))
  have regs : registers c m149 (Edge.dst c.q ⟨.both,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m149,⟨m149,seg,rfl⟩,f.same l149.stable rfl,?_,l149.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m149,m85,m84,m83,m82,m81,m80,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
