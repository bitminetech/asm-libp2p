import Proofs.YamuxEmitRISCV64Copy286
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

theorem step_closeDone (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.closeDone,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l286 : Live c p s t 286 := f.live e pc
  have cond : ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have space : ¬g.room c.q < 12 := cond
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  obtain ⟨m311,lead,cp⟩ := copy286 e g (Record.finish (g.pos c.q)).header enough sp l286 agree dest bytes
  have l311 := cp.live
  have saved (r : Register) (h : r ≠ .PC) (x : r ≠ .nextPC) (y : r ≠ .x5) (z : r ≠ .x10) :
      m311.regs.get? r = t.regs.get? r := cp.kept r ⟨h,x,y,z⟩
  have same := cp.same
  rw [previewHeader] at same
  have delta : Delta p c.rest t m311 := cp.delta.widen (fun _ y => .inr (.inr (.inr (.inl y))))
  have src311 : m311.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex311 := Observed.RISCV64.execute_addi (prepared c.base 311 m311) _ (.Regidx 10) (.Regidx 10) 12 _
    (reg10 _ _ ((prepare_read (by decide)).trans src311)) (put10 _ _)
  let m312 := advanceRegister c.base 311 m311 .x10 ((c.buffers.pos c.q g) + 12#64)
  obtain ⟨h311,l312⟩ := l311.writeReg (j:=312) e .x10 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex311
  have r311 : Recorded c (event c.base 311) m311 m312 := h311.recorded rfl
  have src312 : m312.regs.get? .x10 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex312 := Observed.RISCV64.execute_addi (prepared c.base 312 m312) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src312)) (put19 _ _)
  let m313 := advanceRegister c.base 312 m312 .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64)
  obtain ⟨h312,l313⟩ := l312.writeReg (j:=313) e .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64) rfl (by decide) rfl ex312
  have r312 : Recorded c (event c.base 312) m312 m313 := h312.recorded rfl
  have src313 : m313.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex313 := GSRpc.RISCV64.execute_ori (prepared c.base 313 m313) _ (.Regidx 21) (.Regidx 21) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src313)) (put21 _ _)
  let m314 := advanceRegister c.base 313 m313 .x21 (g.flags ||| 16#64)
  obtain ⟨h313,l314⟩ := l313.writeReg (j:=314) e .x21 (g.flags ||| 16#64) rfl (by decide) rfl ex313
  have r313 : Recorded c (event c.base 313) m313 m314 := h313.recorded rfl
  have tailRun : Segment c.base c.caller m311 (([311,312,313] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m314 :=
    r311 (r312 (r313 (.done _)))
  have regs : registers c m314 (Edge.dst c.q ⟨.closeDone,g⟩) := by as_aux_lemma =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m314,⟨m314,lead.append tailRun,rfl⟩,f.more e l314.stable (delta.same rfl),?_,l314.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    simp only [edits,writer]
    unfold Agree at same ⊢
    exact same
  · simp (disch := decide) only [m314,m313,m312,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
