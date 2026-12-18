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

theorem step_ready (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.ready,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l77 : Live c p s t 77 := f.live e pc
  let m77 := t
  have cond : ¬bit g.flags 6 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have src77 : m77.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex77 := ShellSize.RISCV64.execute_andi (prepared c.base 77 m77) _ (.Regidx 21) (.Regidx 5) 6 _
    (reg21 _ _ ((prepare_read (by decide)).trans src77)) (put5 _ _)
  let m78 := advanceRegister c.base 77 m77 .x5 (g.flags &&& 6#64)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x5 (g.flags &&& 6#64) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have lhs78 : m78.regs.get? .x5 = some ((g.flags &&& 6#64)) := by
    simp (disch := decide) only [m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br78 := branch78 e l78 lhs78
  dsimp only at br78
  have test78 : (g.flags &&& 6#64) = 0#64 := by simpa [bit] using cond
  erw [if_pos test78] at br78
  let m135 := redirect c.base 78 135 m78
  obtain ⟨h78,l135⟩ := l78.taken (j:=135) e br78
  have r78 : Recorded c (event c.base 78) m78 m135 := h78.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.ready,g⟩) m135 :=
    r77 (r78 (.done _))
  have regs : registers c m135 (Edge.dst c.q ⟨.ready,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m135,⟨m135,seg,rfl⟩,f.same l135.stable rfl,?_,l135.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m135,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
