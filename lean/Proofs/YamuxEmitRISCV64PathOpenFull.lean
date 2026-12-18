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

theorem step_openFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l77 : Live c p s t 77 := f.live e pc
  let m77 := t
  have cond : bit g.flags 6 ∧ g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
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
  have test78 : ¬((g.flags &&& 6#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test78] at br78
  let m79 := proceed c.base 78 m78
  obtain ⟨h78,l79⟩ := l78.fall (j:=79) e rfl br78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
  have lhs79 : m79.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs79 : m79.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex79 := Observed.RISCV64.execute_sub (prepared c.base 79 m79) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs79)) (reg19 _ _ ((prepare_read (by decide)).trans rhs79)) (put5 _ _)
  let m80 := advanceRegister c.base 79 m79 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have ex80 := Observed.RISCV64.execute_addi (prepared c.base 80 m80) _ (.Regidx 0) (.Regidx 6) 12 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 80 m80) = .ok 0#64 _ from rfl) (put6 _ _)
  let m81 := advanceRegister c.base 80 m80 .x6 (12#64)
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x6 (12#64) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have lhs81 : m81.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs81 : m81.regs.get? .x6 = some ((12#64)) := by
    simp (disch := decide) only [m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br81 := branch81 e l81 lhs81 rhs81
  dsimp only at br81
  have test81 : (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((12#64)).toNat := by rw [gap]; exact cond.2
  erw [if_pos test81] at br81
  let m318 := redirect c.base 81 318 m81
  obtain ⟨h81,l318⟩ := l81.taken (j:=318) e br81
  have r81 : Recorded c (event c.base 81) m81 m318 := h81.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.openFull,g⟩) m318 :=
    r77 (r78 (r79 (r80 (r81 (.done _)))))
  have regs : registers c m318 (Edge.dst c.q ⟨.openFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m318,⟨m318,seg,rfl⟩,f.same l318.stable rfl,?_,l318.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m318,m81,m80,m79,m78,m77,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
