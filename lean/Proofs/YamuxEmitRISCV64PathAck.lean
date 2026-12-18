import Proofs.YamuxEmitRISCV64Copy102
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

theorem step_ack (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.ack,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l102 : Live c p s t 102 := f.live e pc
  have cond : bit g.flags 4 ∧ ¬g.room c.q < 12 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have space : ¬g.room c.q < 12 := cond.2
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  obtain ⟨m127,lead,cp⟩ := copy102 e g (opening c.q g).header enough sp l102 agree dest bytes
  have l127 := cp.live
  have saved (r : Register) (h : r ≠ .PC) (x : r ≠ .nextPC) (y : r ≠ .x5) (z : r ≠ .x10) :
      m127.regs.get? r = t.regs.get? r := cp.kept r ⟨h,x,y,z⟩
  have same := cp.same
  rw [previewHeader] at same
  have delta : Delta p c.rest t m127 := cp.delta.widen (fun _ y => .inr (.inr (.inr (.inl y))))
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  have src127 : m127.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex127 := Observed.RISCV64.execute_addi (prepared c.base 127 m127) _ (.Regidx 10) (.Regidx 10) 12 _
    (reg10 _ _ ((prepare_read (by decide)).trans src127)) (put10 _ _)
  let m128 := advanceRegister c.base 127 m127 .x10 ((c.buffers.pos c.q g) + 12#64)
  obtain ⟨h127,l128⟩ := l127.writeReg (j:=128) e .x10 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex127
  have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
  have src128 : m128.regs.get? .x10 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex128 := Observed.RISCV64.execute_addi (prepared c.base 128 m128) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src128)) (put19 _ _)
  let m129 := advanceRegister c.base 128 m128 .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64)
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x19 (((c.buffers.pos c.q g) + 12#64) + 0#64) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  have src129 : m129.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex129 := ShellSize.RISCV64.execute_andi (prepared c.base 129 m129) _ (.Regidx 21) (.Regidx 5) 4 _
    (reg21 _ _ ((prepare_read (by decide)).trans src129)) (put5 _ _)
  let m130 := advanceRegister c.base 129 m129 .x5 (g.flags &&& 4#64)
  obtain ⟨h129,l130⟩ := l129.writeReg (j:=130) e .x5 (g.flags &&& 4#64) rfl (by decide) rfl ex129
  have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
  have lhs130 : m130.regs.get? .x5 = some ((g.flags &&& 4#64)) := by
    simp (disch := decide) only [m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br130 := branch130 e l130 lhs130
  dsimp only at br130
  have test130 : ¬((g.flags &&& 4#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test130] at br130
  let m131 := proceed c.base 130 m130
  obtain ⟨h130,l131⟩ := l130.fall (j:=131) e rfl br130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have ptr131 : m131.regs.get? .x9 = some ((c.buffers.connection c.q)) := by
    simp (disch := decide) only [m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok131 : c.readable ((c.buffers.connection c.q)+1536) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,backlogField valid,by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read131 : loadWord p m131 ((c.buffers.connection c.q)+1536) = g.backlog := by
    rw [sameRead p (show m131.mem = m127.mem from rfl)]
    have old := cp.readState e (backlogField valid)
    simp only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] at old ⊢
    erw [old]
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using md.backlog
  let m132 := advanceRegister c.base 131 m131 .x5 (g.backlog)
  obtain ⟨h131,l132⟩ := l131.load (j:=132) (ptr:=(c.buffers.connection c.q)) (a:=(c.buffers.connection c.q)+1536) (word:=g.backlog) e
    (.Regidx 9) (.Regidx 5) 1536 .x5 id rfl ok131 (alignRead e ok131) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr131))
    read131 put5 rfl (by decide) rfl
  have r131 : Recorded c (event c.base 131 (some ((c.buffers.connection c.q)+1536,8))) m131 m132 := by
    apply h131.recorded
    change event c.base 131 ((m131.regs.get? .x9).map (fun y => (y + (1536#64),8))) = _
    rw [ptr131]; rfl
  have src132 : m132.regs.get? .x5 = some ((g.backlog)) := by
    simp (disch := decide) only [m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex132 := Observed.RISCV64.execute_addi (prepared c.base 132 m132) _ (.Regidx 5) (.Regidx 5) 4095 _
    (reg5 _ _ ((prepare_read (by decide)).trans src132)) (put5 _ _)
  let m133 := advanceRegister c.base 132 m132 .x5 (g.backlog-1)
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x5 (g.backlog-1) rfl (by decide) rfl (by rw [BitVec.sub_eq_add_neg,show (-1 : Word) = 18446744073709551615#64 by decide]; exact ex132)
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have ptr133 : m133.regs.get? .x9 = some ((c.buffers.connection c.q)) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val133 : m133.regs.get? .x5 = some ((g.backlog-1)) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m134 := storeAdvanced p c.base 133 m133 ((c.buffers.connection c.q)+1536) ((g.backlog-1))
  have ok133 : c.writable ((c.buffers.connection c.q)+1536) := .inr (.inr ⟨_,backlogField valid,by simp [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h133,l134⟩ := l133.store (j:=134) (word:=(g.backlog-1)) (ptr:=(c.buffers.connection c.q)) (a:=(c.buffers.connection c.q)+1536) e
    (.Regidx 5) (.Regidx 9) 1536 rfl ok133 (alignWrite e ok133) rfl
    (reg9 _ _ ((prepare_read (by decide)).trans ptr133)) (reg5 _ _ ((prepare_read (by decide)).trans val133)) rfl
  have r133 : Recorded c (event c.base 133 (some ((c.buffers.connection c.q)+1536,8))) m133 m134 := by
    apply h133.recorded
    change event c.base 133 ((m133.regs.get? .x9).map (fun y => (y + (1536#64),8))) = _
    rw [ptr133]; rfl
  have prior133 : Delta p c.rest t m133 := delta.same rfl
  have delta133 : Delta p c.rest t m134 := by
    apply Delta.same (Delta.set e prior133 ok133 _ ((g.backlog-1))) rfl
    intro x hx
    apply Or.inr;apply Or.inl
    apply statePart e (backlogField valid)
    simpa only [Call.buffers,Addresses.connection,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using hx
  have src134 : m134.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex134 := ShellSize.RISCV64.execute_andi (prepared c.base 134 m134) _ (.Regidx 21) (.Regidx 21) 4089 _
    (reg21 _ _ ((prepare_read (by decide)).trans src134)) (put21 _ _)
  let m135 := advanceRegister c.base 134 m134 .x21 (g.flags &&& 18446744073709551609#64)
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x21 (g.flags &&& 18446744073709551609#64) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  have tailRun : Segment c.base c.caller m127 (([127,128,129,130,131,132,133,134] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m135 :=
    r127 (r128 (r129 (r130 (r131 (r132 (r133 (r134 (.done _))))))))
  have regs : registers c m135 (Edge.dst c.q ⟨.ack,g⟩) := by as_aux_lemma =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m135,⟨m135,lead.append tailRun,rfl⟩,f.more e l135.stable (delta133.same rfl),?_,l135.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    simp only [edits,writer]
    exact Delta.same (P:=c.scratch) (same.word ((c.buffers.connection c.q)+1536) ((g.backlog-1))) rfl
  · simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
