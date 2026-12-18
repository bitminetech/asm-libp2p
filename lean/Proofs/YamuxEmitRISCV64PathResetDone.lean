import Proofs.YamuxEmitRISCV64Copy48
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
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_resetDone (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.resetDone,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l48 : Live c p s t 48 := f.live e pc
  have cond : ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have space : ¬g.room c.q < 12 := cond
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  obtain ⟨m73,lead,cp⟩ := copy48 e g (Record.reset (g.pos c.q)).header enough sp l48 agree dest bytes
  have l73 := cp.live
  have saved (r : Register) (h : r ≠ .PC) (x : r ≠ .nextPC) (y : r ≠ .x5) (z : r ≠ .x10) :
      m73.regs.get? r = t.regs.get? r := cp.kept r ⟨h,x,y,z⟩
  have same := cp.same
  rw [previewHeader] at same
  have delta : Delta p c.rest t m73 := cp.delta.widen (fun _ y => .inr (.inr (.inr (.inl y))))
  have src73 : m73.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex73 := Observed.RISCV64.execute_addi (prepared c.base 73 m73) _ (.Regidx 10) (.Regidx 10) 12 _
    (reg10 _ _ ((prepare_read (by decide)).trans src73)) (put10 _ _)
  let m74 := advanceRegister c.base 73 m73 .x10 ((c.buffers.pos c.q g) + 12#64)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x10 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have src74 : m74.regs.get? .x10 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex74 := Observed.RISCV64.execute_addi (prepared c.base 74 m74) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src74)) (put19 _ _)
  let m75 := advanceRegister c.base 74 m74 .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64)
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have src75 : m75.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex75 := GSRpc.RISCV64.execute_ori (prepared c.base 75 m75) _ (.Regidx 21) (.Regidx 21) 256 _
    (reg21 _ _ ((prepare_read (by decide)).trans src75)) (put21 _ _)
  let m76 := advanceRegister c.base 75 m75 .x21 (g.flags ||| 256#64)
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x21 (g.flags ||| 256#64) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  let m318 := redirect c.base 76 318 m76
  obtain ⟨h76,l318⟩ := jump76 e l76
  have r76 : Recorded c (event c.base 76) m76 m318 := h76.recorded rfl
  have tailRun : Segment c.base c.caller m73 (([73,74,75,76] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m318 :=
    r73 (r74 (r75 (r76 (.done _))))
  have regs : registers c m318 (Edge.dst c.q ⟨.resetDone,g⟩) := by as_aux_lemma =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m318,⟨m318,lead.append tailRun,rfl⟩,f.more e l318.stable (delta.same rfl),?_,l318.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    simp only [edits,writer]
    unfold Agree at same ⊢
    exact same
  · simp (disch := decide) only [m318,m76,m75,m74,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
