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

theorem step_openFull (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openFull,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  have l34 : Live c p s t 34 := f.live e pc
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  let m34 := t
  have cond : bit g.flags 2 ∧ g.room c.q < 48 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have src34 : m34.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex34 := ShellSize.RISCV64.execute_andi (prepared c.base 34 m34) _ (.Regidx 21) (.Regidx 5) 2 _
    (reg21 _ _ ((prepare_read (by decide)).trans src34)) (put5 _ _)
  let m35 := advanceRegister c.base 34 m34 .x5 (g.flags &&& 2#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x5 (g.flags &&& 2#64) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have lhs35 : m35.regs.get? .x5 = some ((g.flags &&& 2#64)) := by
    simp (disch := decide) only [m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br35 := branch35 e l35 lhs35
  dsimp only at br35
  have test35 : ¬((g.flags &&& 2#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test35] at br35
  let m36 := proceed c.base 35 m35
  obtain ⟨h35,l36⟩ := l35.fall (j:=36) e rfl br35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have lhs36 : m36.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs36 : m36.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex36 := Observed.RISCV64.execute_sub (prepared c.base 36 m36) _ (.Regidx 19) (.Regidx 20) (.Regidx 5) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs36)) (reg19 _ _ ((prepare_read (by decide)).trans rhs36)) (put5 _ _)
  let m37 := advanceRegister c.base 36 m36 .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x5 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ex37 := Observed.RISCV64.execute_addi (prepared c.base 37 m37) _ (.Regidx 0) (.Regidx 6) 48 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 37 m37) = .ok 0#64 _ from rfl) (put6 _ _)
  let m38 := advanceRegister c.base 37 m37 .x6 (48#64)
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x6 (48#64) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have lhs38 : m38.regs.get? .x5 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs38 : m38.regs.get? .x6 = some ((48#64)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have br38 := branch38 e l38 lhs38 rhs38
  dsimp only at br38
  have test38 : (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((48#64)).toNat := by rw [gap]; exact cond.2
  erw [if_pos test38] at br38
  let m149 := redirect c.base 38 149 m38
  obtain ⟨h38,l149⟩ := l38.taken (j:=149) e br38
  have r38 : Recorded c (event c.base 38) m38 m149 := h38.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.openFull,g⟩) m149 :=
    r34 (r35 (r36 (r37 (r38 (.done _)))))
  have regs : registers c m149 (Edge.dst c.q ⟨.openFull,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
    · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Edge.dst,opened,resetCursor,finCursor,current,afterWrite] <;> rfl
  refine ⟨m149,⟨m149,seg,rfl⟩,f.same l149.stable rfl,?_,l149.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m149,m38,m37,m36,m35,m34,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl

end Libp2p.MplexEmit.RISCV64
