import Proofs.YamuxEmitRISCV64Copy157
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

theorem step_updateDone (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.updateDone,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l157 : Live c p s t 157 := f.live e pc
  have cond : ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have space : ¬g.room c.q < 12 := cond
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  obtain ⟨m182,lead,cp⟩ := copy157 e g (grant c.q g).header enough sp l157 agree dest bytes
  have l182 := cp.live
  have saved (r : Register) (h : r ≠ .PC) (x : r ≠ .nextPC) (y : r ≠ .x5) (z : r ≠ .x10) :
      m182.regs.get? r = t.regs.get? r := cp.kept r ⟨h,x,y,z⟩
  have same := cp.same
  rw [previewHeader] at same
  have delta : Delta p c.rest t m182 := cp.delta.widen (fun _ y => .inr (.inr (.inr (.inl y))))
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have src182 : m182.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex182 := Observed.RISCV64.execute_addi (prepared c.base 182 m182) _ (.Regidx 10) (.Regidx 10) 12 _
    (reg10 _ _ ((prepare_read (by decide)).trans src182)) (put10 _ _)
  let m183 := advanceRegister c.base 182 m182 .x10 ((c.buffers.pos c.q g) + 12#64)
  obtain ⟨h182,l183⟩ := l182.writeReg (j:=183) e .x10 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex182
  have r182 : Recorded c (event c.base 182) m182 m183 := h182.recorded rfl
  have src183 : m183.regs.get? .x10 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex183 := Observed.RISCV64.execute_addi (prepared c.base 183 m183) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src183)) (put19 _ _)
  let m184 := advanceRegister c.base 183 m183 .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64)
  obtain ⟨h183,l184⟩ := l183.writeReg (j:=184) e .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64) rfl (by decide) rfl ex183
  have r183 : Recorded c (event c.base 183) m183 m184 := h183.recorded rfl
  have ptr184 : m184.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok184 : c.readable ((c.buffers.stream c.q)+80) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 80 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read184 : loadWord p m184 ((c.buffers.stream c.q)+80) = g.pending := by
    rw [sameRead p (show m184.mem = m182.mem from rfl)]
    have old := cp.readState e (streamField valid 80 (by decide) (by decide))
    simp only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] at old ⊢
    erw [old]
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using md.pending
  let m185 := advanceRegister c.base 184 m184 .x5 (g.pending)
  obtain ⟨h184,l185⟩ := l184.load (j:=185) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+80) (word:=g.pending) e
    (.Regidx 18) (.Regidx 5) 80 .x5 id rfl ok184 (alignRead e ok184) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr184))
    read184 put5 rfl (by decide) rfl
  have r184 : Recorded c (event c.base 184 (some ((c.buffers.stream c.q)+80,8))) m184 m185 := by
    apply h184.recorded
    change event c.base 184 ((m184.regs.get? .x18).map (fun y => (y + (80#64),8))) = _
    rw [ptr184]; rfl
  have ptr185 : m185.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok185 : c.readable ((c.buffers.stream c.q)+72) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 72 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read185 : loadWord p m185 ((c.buffers.stream c.q)+72) = g.receive := by
    rw [sameRead p (show m185.mem = m182.mem from rfl)]
    have old := cp.readState e (streamField valid 72 (by decide) (by decide))
    simp only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] at old ⊢
    erw [old]
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using md.receive
  let m186 := advanceRegister c.base 185 m185 .x6 (g.receive)
  obtain ⟨h185,l186⟩ := l185.load (j:=186) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+72) (word:=g.receive) e
    (.Regidx 18) (.Regidx 6) 72 .x6 id rfl ok185 (alignRead e ok185) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr185))
    read185 put6 rfl (by decide) rfl
  have r185 : Recorded c (event c.base 185 (some ((c.buffers.stream c.q)+72,8))) m185 m186 := by
    apply h185.recorded
    change event c.base 185 ((m185.regs.get? .x18).map (fun y => (y + (72#64),8))) = _
    rw [ptr185]; rfl
  have lhs186 : m186.regs.get? .x6 = some ((g.receive)) := by
    simp (disch := decide) only [m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs186 : m186.regs.get? .x5 = some ((g.pending)) := by
    simp (disch := decide) only [m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex186 := Observed.RISCV64.execute_add (prepared c.base 186 m186) _ (.Regidx 5) (.Regidx 6) (.Regidx 6) _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs186)) (reg5 _ _ ((prepare_read (by decide)).trans rhs186)) (put6 _ _)
  let m187 := advanceRegister c.base 186 m186 .x6 ((g.receive) + (g.pending))
  obtain ⟨h186,l187⟩ := l186.writeReg (j:=187) e .x6 ((g.receive) + (g.pending)) rfl (by decide) rfl ex186
  have r186 : Recorded c (event c.base 186) m186 m187 := h186.recorded rfl
  have ptr187 : m187.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val187 : m187.regs.get? .x6 = some (((g.receive) + (g.pending))) := by
    simp (disch := decide) only [m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m188 := storeAdvanced p c.base 187 m187 ((c.buffers.stream c.q)+72) (((g.receive) + (g.pending)))
  have ok187 : c.writable ((c.buffers.stream c.q)+72) := .inr (.inr ⟨_,streamField valid 72 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h187,l188⟩ := l187.store (j:=188) (word:=((g.receive) + (g.pending))) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+72) e
    (.Regidx 6) (.Regidx 18) 72 rfl ok187 (alignWrite e ok187) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr187)) (reg6 _ _ ((prepare_read (by decide)).trans val187)) rfl
  have r187 : Recorded c (event c.base 187 (some ((c.buffers.stream c.q)+72,8))) m187 m188 := by
    apply h187.recorded
    change event c.base 187 ((m187.regs.get? .x18).map (fun y => (y + (72#64),8))) = _
    rw [ptr187]; rfl
  have prior187 : Delta p c.rest t m187 := delta.same rfl
  have delta187 : Delta p c.rest t m188 := by
    apply Delta.same (Delta.set e prior187 ok187 _ (((g.receive) + (g.pending)))) rfl
    intro x hx
    apply Or.inr;apply Or.inl
    apply statePart e (streamField valid 72 (by decide) (by decide))
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using hx
  have ptr188 : m188.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m189 := storeAdvanced p c.base 188 m188 ((c.buffers.stream c.q)+80) (0#64)
  have ok188 : c.writable ((c.buffers.stream c.q)+80) := .inr (.inr ⟨_,streamField valid 80 (by decide) (by decide),by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h188,l189⟩ := l188.store (j:=189) (word:=0#64) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+80) e
    (.Regidx 0) (.Regidx 18) 80 rfl ok188 (alignWrite e ok188) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr188)) rfl rfl
  have r188 : Recorded c (event c.base 188 (some ((c.buffers.stream c.q)+80,8))) m188 m189 := by
    apply h188.recorded
    change event c.base 188 ((m188.regs.get? .x18).map (fun y => (y + (80#64),8))) = _
    rw [ptr188]; rfl
  have prior188 : Delta p c.rest t m188 := delta187.same rfl
  have delta188 : Delta p c.rest t m189 := by
    apply Delta.same (Delta.set e prior188 ok188 _ (0#64)) rfl
    intro x hx
    apply Or.inr;apply Or.inl
    apply statePart e (streamField valid 80 (by decide) (by decide))
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using hx
  have tailRun : Segment c.base c.caller m182 (([182,183,184,185,186,187,188] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m189 :=
    r182 (r183 (r184 (r185 (r186 (r187 (r188 (.done _)))))))
  have regs : registers c m189 (Edge.dst c.q ⟨.updateDone,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m189,⟨m189,lead.append tailRun,rfl⟩,f.more e l189.stable (delta188.same rfl),?_,l189.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) ((same.word ((c.buffers.stream c.q)+72) (((g.receive) + (g.pending)))).word ((c.buffers.stream c.q)+80) (0#64)) rfl
  · simp (disch := decide) only [m189,m188,m187,m186,m185,m184,m183,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
