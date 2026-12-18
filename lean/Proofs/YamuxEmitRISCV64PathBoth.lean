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

theorem step_both (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.both,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l314 : Live c p s t 314 := f.live e pc
  let m314 := t
  have cond : g.flags &&& 80 = 80 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have src314 : m314.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex314 := ShellSize.RISCV64.execute_andi (prepared c.base 314 m314) _ (.Regidx 21) (.Regidx 5) 80 _
    (reg21 _ _ ((prepare_read (by decide)).trans src314)) (put5 _ _)
  let m315 := advanceRegister c.base 314 m314 .x5 (g.flags &&& 80#64)
  obtain ⟨h314,l315⟩ := l314.writeReg (j:=315) e .x5 (g.flags &&& 80#64) rfl (by decide) rfl ex314
  have r314 : Recorded c (event c.base 314) m314 m315 := h314.recorded rfl
  have ex315 := Observed.RISCV64.execute_addi (prepared c.base 315 m315) _ (.Regidx 0) (.Regidx 6) 80 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 315 m315) = .ok 0#64 _ from rfl) (put6 _ _)
  let m316 := advanceRegister c.base 315 m315 .x6 (80#64)
  obtain ⟨h315,l316⟩ := l315.writeReg (j:=316) e .x6 (80#64) rfl (by decide) rfl ex315
  have r315 : Recorded c (event c.base 315) m315 m316 := h315.recorded rfl
  have lhs316 : m316.regs.get? .x5 = some ((g.flags &&& 80#64)) := by
    simp (disch := decide) only [m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs316 : m316.regs.get? .x6 = some ((80#64)) := by
    simp (disch := decide) only [m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br316 := branch316 e l316 lhs316 rhs316
  dsimp only at br316
  have test316 : ¬((g.flags &&& 80#64) ≠ (80#64)) := not_not_intro cond
  erw [if_neg test316] at br316
  let m317 := proceed c.base 316 m316
  obtain ⟨h316,l317⟩ := l316.fall (j:=317) e rfl br316
  have r316 : Recorded c (event c.base 316) m316 m317 := h316.recorded rfl
  have src317 : m317.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex317 := GSRpc.RISCV64.execute_ori (prepared c.base 317 m317) _ (.Regidx 21) (.Regidx 21) 256 _
    (reg21 _ _ ((prepare_read (by decide)).trans src317)) (put21 _ _)
  let m318 := advanceRegister c.base 317 m317 .x21 (g.flags ||| 256#64)
  obtain ⟨h317,l318⟩ := l317.writeReg (j:=318) e .x21 (g.flags ||| 256#64) rfl (by decide) rfl ex317
  have r317 : Recorded c (event c.base 317) m317 m318 := h317.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.both,g⟩) m318 :=
    r314 (r315 (r316 (r317 (.done _))))
  have regs : registers c m318 (Edge.dst c.q ⟨.both,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m318,⟨m318,seg,rfl⟩,f.same l318.stable rfl,?_,l318.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m318,m317,m316,m315,m314,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
