import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l263 : Live c p s t 263 := f.live e pc
  let m263 := t
  have cond : bit g.flags 8 ∧ bit g.flags 16 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have src263 : m263.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex263 := ShellSize.RISCV64.execute_andi (prepared c.base 263 m263) _ (.Regidx 21) (.Regidx 5) 8 _
    (reg21 _ _ ((prepare_read (by decide)).trans src263)) (put5 _ _)
  let m264 := advanceRegister c.base 263 m263 .x5 (g.flags &&& 8#64)
  obtain ⟨h263,l264⟩ := l263.writeReg (j:=264) e .x5 (g.flags &&& 8#64) rfl (by decide) rfl ex263
  have r263 : Recorded c (event c.base 263) m263 m264 := h263.recorded rfl
  have lhs264 : m264.regs.get? .x5 = some ((g.flags &&& 8#64)) := by
    simp (disch := decide) only [m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br264 := branch264 e l264 lhs264
  dsimp only at br264
  have test264 : ¬((g.flags &&& 8#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test264] at br264
  let m265 := proceed c.base 264 m264
  obtain ⟨h264,l265⟩ := l264.fall (j:=265) e rfl br264
  have r264 : Recorded c (event c.base 264) m264 m265 := h264.recorded rfl
  have src265 : m265.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex265 := ShellSize.RISCV64.execute_andi (prepared c.base 265 m265) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src265)) (put5 _ _)
  let m266 := advanceRegister c.base 265 m265 .x5 (g.flags &&& 16#64)
  obtain ⟨h265,l266⟩ := l265.writeReg (j:=266) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex265
  have r265 : Recorded c (event c.base 265) m265 m266 := h265.recorded rfl
  have lhs266 : m266.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br266 := branch266 e l266 lhs266
  dsimp only at br266
  have test266 : (g.flags &&& 16#64) ≠ 0#64 := by simpa [bit] using cond.2
  erw [if_pos test266] at br266
  let m314 := redirect c.base 266 314 m266
  obtain ⟨h266,l314⟩ := l266.taken (j:=314) e br266
  have r266 : Recorded c (event c.base 266) m266 m314 := h266.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.finSent,g⟩) m314 :=
    r263 (r264 (r265 (r266 (.done _))))
  have regs : registers c m314 (Edge.dst c.q ⟨.finSent,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m314,⟨m314,seg,rfl⟩,f.same l314.stable rfl,?_,l314.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m314,m266,m265,m264,m263,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
