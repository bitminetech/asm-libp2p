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

theorem step_resetFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.resetFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l25 : Live c p s t 25 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m25 := t
  have cond : bit g.flags 32 ∧ g.room c.q < 16 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src25 : m25.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex25 := ShellSize.RISCV64.execute_andi (prepared c.base 25 m25) _ (.Regidx 21) (.Regidx 5) 32 _
    (reg21 _ _ ((prepare_read (by decide)).trans src25)) (put5 _ _)
  let m26 := advanceRegister c.base 25 m25 .x5 (g.flags &&& 32#64)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (g.flags &&& 32#64) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have lhs26 : m26.regs.get? .x5 = some ((g.flags &&& 32#64)) := by
    simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br26 := branch26 e l26 lhs26
  dsimp only at br26
  have test26 : ¬((g.flags &&& 32#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test26] at br26
  let m27 := proceed c.base 26 m26
  obtain ⟨h26,l27⟩ := l26.fall (j:=27) e rfl br26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have lhs27 : m27.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs27 : m27.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex27 := Observed.RISCV64.execute_sub (prepared c.base 27 m27) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs27)) (reg19 _ _ ((prepare_read (by decide)).trans rhs27)) (put5 _ _)
  let m28 := advanceRegister c.base 27 m27 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have ex28 := Observed.RISCV64.execute_addi (prepared c.base 28 m28) _ (.Regidx 0) (.Regidx 6) 16 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 28 m28) = .ok 0#64 _ from rfl) (put6 _ _)
  let m29 := advanceRegister c.base 28 m28 .x6 (16#64)
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x6 (16#64) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have lhs29 : m29.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs29 : m29.regs.get? .x6 = some ((16#64)) := by
    simp (disch := decide) only [m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br29 := branch29 e l29 lhs29 rhs29
  dsimp only at br29
  have test29 : (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((16#64)).toNat := by rw [gap]; exact cond.2
  erw [if_pos test29] at br29
  let m149 := redirect c.base 29 149 m29
  obtain ⟨h29,l149⟩ := l29.taken (j:=149) e br29
  have r29 : Recorded c (event c.base 29) m29 m149 := h29.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.resetFull,g⟩) m149 :=
    r25 (r26 (r27 (r28 (r29 (.done _)))))
  have regs : registers c m149 (Edge.dst c.q ⟨.resetFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m149,⟨m149,seg,rfl⟩,f.same l149.stable rfl,?_,l149.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m149,m29,m28,m27,m26,m25,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
