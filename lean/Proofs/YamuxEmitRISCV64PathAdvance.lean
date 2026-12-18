import Proofs.YamuxEmitRISCV64Copy232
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

theorem step_advance (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.advance h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l232 : Live c p s t 232 := f.live e pc
  have queue : g.queue = h::xs := ok.1
  have cond : g.credit ≠ 0 ∧ ¬g.room c.q < 13 := ok.2
  have exreg : t.regs.get? .x23 = some (ChunkTake.count (take c.q g h)) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have space : ¬g.room c.q < 12 := by have h13 : ¬ g.room c.q < 13 := cond.2; bv_omega
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  obtain ⟨m257,lead,cp⟩ := copy232 e g (writing c.q g h).header enough sp l232 agree dest bytes
  have l257 := cp.live
  have saved (r : Register) (h : r ≠ .PC) (x : r ≠ .nextPC) (y : r ≠ .x5) (z : r ≠ .x10) :
      m257.regs.get? r = t.regs.get? r := cp.kept r ⟨h,x,y,z⟩
  have same := cp.same
  rw [previewHeader] at same
  have delta : Delta p c.rest t m257 := cp.delta.widen (fun _ y => .inr (.inr (.inr (.inl y))))
  have cr : loadWord p t (c.buffers.stream c.q+64) = g.credit := by
    have d := readState e agree _ (streamField valid 64 (by decide) (by decide))
    have a := e.view.pending rs g h xs path
    simp only [model,word,Call.buffers,Addresses.stream,BitVec.ofNat_add,BitVec.add_assoc] at d a ⊢
    exact d.trans a
  have src257 : m257.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have ex257 := Observed.RISCV64.execute_addi (prepared c.base 257 m257) _ (.Regidx 10) (.Regidx 10) 12 _
    (reg10 _ _ ((prepare_read (by decide)).trans src257)) (put10 _ _)
  let m258 := advanceRegister c.base 257 m257 .x10 ((c.buffers.pos c.q g) + 12#64)
  obtain ⟨h257,l258⟩ := l257.writeReg (j:=258) e .x10 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex257
  have r257 : Recorded c (event c.base 257) m257 m258 := h257.recorded rfl
  have lhs258 : m258.regs.get? .x10 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have rhs258 : m258.regs.get? .x23 = some ((ChunkTake.count (take c.q g h))) := by
    simp (disch := decide) only [m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have ex258 := Observed.RISCV64.execute_add (prepared c.base 258 m258) _ (.Regidx 23) (.Regidx 10) (.Regidx 19) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs258)) (reg23 _ _ ((prepare_read (by decide)).trans rhs258)) (put19 _ _)
  let m259 := advanceRegister c.base 258 m258 .x19 (((c.buffers.pos c.q g) + 12#64) + (ChunkTake.count (take c.q g h)))
  obtain ⟨h258,l259⟩ := l258.writeReg (j:=259) e .x19 (((c.buffers.pos c.q g) + 12#64) + (ChunkTake.count (take c.q g h))) rfl (by decide) rfl ex258
  have r258 : Recorded c (event c.base 258) m258 m259 := h258.recorded rfl
  have ptr259 : m259.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have ok259 : c.readable ((c.buffers.stream c.q)+64) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 64 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read259 : loadWord p m259 ((c.buffers.stream c.q)+64) = g.credit := by
    rw [sameRead p (show m259.mem = m257.mem from rfl)]
    have old := cp.readState e (streamField valid 64 (by decide) (by decide))
    simp only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] at old ⊢
    erw [old]
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using cr
  let m260 := advanceRegister c.base 259 m259 .x5 (g.credit)
  obtain ⟨h259,l260⟩ := l259.load (j:=260) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+64) (word:=g.credit) e
    (.Regidx 18) (.Regidx 5) 64 .x5 id rfl ok259 (alignRead e ok259) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr259))
    read259 put5 rfl (by decide) rfl
  have r259 : Recorded c (event c.base 259 (some ((c.buffers.stream c.q)+64,8))) m259 m260 := by
    apply h259.recorded
    change event c.base 259 ((m259.regs.get? .x18).map (fun y => (y + (64#64),8))) = _
    rw [ptr259]; rfl
  have lhs260 : m260.regs.get? .x5 = some ((g.credit)) := by
    simp (disch := decide) only [m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have rhs260 : m260.regs.get? .x23 = some ((ChunkTake.count (take c.q g h))) := by
    simp (disch := decide) only [m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have ex260 := Observed.RISCV64.execute_sub (prepared c.base 260 m260) _ (.Regidx 23) (.Regidx 5) (.Regidx 5) _ _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs260)) (reg23 _ _ ((prepare_read (by decide)).trans rhs260)) (put5 _ _)
  let m261 := advanceRegister c.base 260 m260 .x5 ((g.credit) - (ChunkTake.count (take c.q g h)))
  obtain ⟨h260,l261⟩ := l260.writeReg (j:=261) e .x5 ((g.credit) - (ChunkTake.count (take c.q g h))) rfl (by decide) rfl ex260
  have r260 : Recorded c (event c.base 260) m260 m261 := h260.recorded rfl
  have ptr261 : m261.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  have val261 : m261.regs.get? .x5 = some (((g.credit) - (ChunkTake.count (take c.q g h)))) := by
    simp (disch := decide) only [m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl
  let m262 := storeAdvanced p c.base 261 m261 ((c.buffers.stream c.q)+64) (((g.credit) - (ChunkTake.count (take c.q g h))))
  have ok261 : c.writable ((c.buffers.stream c.q)+64) := .inr (.inr ⟨_,streamField valid 64 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h261,l262⟩ := l261.store (j:=262) (word:=((g.credit) - (ChunkTake.count (take c.q g h)))) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+64) e
    (.Regidx 5) (.Regidx 18) 64 rfl ok261 (alignWrite e ok261) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr261)) (reg5 _ _ ((prepare_read (by decide)).trans val261)) rfl
  have r261 : Recorded c (event c.base 261 (some ((c.buffers.stream c.q)+64,8))) m261 m262 := by
    apply h261.recorded
    change event c.base 261 ((m261.regs.get? .x18).map (fun y => (y + (64#64),8))) = _
    rw [ptr261]; rfl
  have prior261 : Delta p c.rest t m261 := delta.same rfl
  have delta261 : Delta p c.rest t m262 := by
    apply Delta.same (Delta.set e prior261 ok261 _ (((g.credit) - (ChunkTake.count (take c.q g h))))) rfl
    intro x hx
    apply Or.inr;apply Or.inl
    apply statePart e (streamField valid 64 (by decide) (by decide))
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using hx
  let m189 := redirect c.base 262 189 m262
  obtain ⟨h262,l189⟩ := jump262 e l262
  have r262 : Recorded c (event c.base 262) m262 m189 := h262.recorded rfl
  have tailRun : Segment c.base c.caller m257 (([257,258,259,260,261,262] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m189 :=
    r257 (r258 (r259 (r260 (r261 (r262 (.done _))))))
  have regs : registers c m189 (Edge.dst c.q ⟨.advance h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m189,⟨m189,lead.append tailRun,rfl⟩,f.more e l189.stable (delta261.same rfl),?_,l189.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) (same.word ((c.buffers.stream c.q)+64) (((g.credit) - (ChunkTake.count (take c.q g h))))) rfl
  · simp (disch := decide) only [m189,m262,m261,m260,m259,m258,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,exreg] <;> rfl

end Libp2p.YamuxEmit.RISCV64
