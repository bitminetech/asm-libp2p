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

theorem step_finSent (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.finSent,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l69 : Live c p s t 69 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m69 := t
  have cond : bit g.flags 8 ∧ bit g.flags 16 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have src69 : m69.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex69 := ShellSize.RISCV64.execute_andi (prepared c.base 69 m69) _ (.Regidx 21) (.Regidx 5) 8 _
    (reg21 _ _ ((prepare_read (by decide)).trans src69)) (put5 _ _)
  let m70 := advanceRegister c.base 69 m69 .x5 (g.flags &&& 8#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x5 (g.flags &&& 8#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have lhs70 : m70.regs.get? .x5 = some ((g.flags &&& 8#64)) := by
    simp (disch := decide) only [m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br70 := branch70 e l70 lhs70
  dsimp only at br70
  have test70 : ¬((g.flags &&& 8#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test70] at br70
  let m71 := proceed c.base 70 m70
  obtain ⟨h70,l71⟩ := l70.fall (j:=71) e rfl br70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have src71 : m71.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex71 := ShellSize.RISCV64.execute_andi (prepared c.base 71 m71) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src71)) (put5 _ _)
  let m72 := advanceRegister c.base 71 m71 .x5 (g.flags &&& 16#64)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have lhs72 : m72.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br72 := branch72 e l72 lhs72
  dsimp only at br72
  have test72 : (g.flags &&& 16#64) ≠ 0#64 := by simpa [bit] using cond.2
  erw [if_pos test72] at br72
  let m80 := redirect c.base 72 80 m72
  obtain ⟨h72,l80⟩ := l72.taken (j:=80) e br72
  have r72 : Recorded c (event c.base 72) m72 m80 := h72.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.finSent,g⟩) m80 :=
    r69 (r70 (r71 (r72 (.done _))))
  have regs : registers c m80 (Edge.dst c.q ⟨.finSent,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m80,⟨m80,seg,rfl⟩,f.same l80.stable rfl,?_,l80.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m80,m72,m71,m70,m69,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
