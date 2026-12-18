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

theorem step_dataFull (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.dataFull h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l189 : Live c p s t 189 := f.live e pc
  let m189 := t
  have queue : g.queue = h::xs := ok.1
  have cond : g.credit ≠ 0 ∧ g.room c.q < 13 := ok.2
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  obtain ⟨headEq,headNe,_,_⟩ := headFacts valid queue
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have ptr189 : m189.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok189 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read189 : loadWord p m189 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m189.mem = t.mem from rfl)]
    exact md.head
  let m190 := advanceRegister c.base 189 m189 .x5 (g.head)
  obtain ⟨h189,l190⟩ := l189.load (j:=190) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 18) (.Regidx 5) 88 .x5 id rfl ok189 (alignRead e ok189) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr189))
    read189 put5 rfl (by decide) rfl
  have r189 : Recorded c (event c.base 189 (some ((c.buffers.stream c.q)+88,8))) m189 m190 := by
    apply h189.recorded
    change event c.base 189 ((m189.regs.get? .x18).map (fun y => (y + (88#64),8))) = _
    rw [ptr189]; rfl
  have ex190 := Observed.RISCV64.execute_addi (prepared c.base 190 m190) _ (.Regidx 0) (.Regidx 6) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 190 m190) = .ok 0#64 _ from rfl) (put6 _ _)
  let m191 := advanceRegister c.base 190 m190 .x6 (18446744073709551615#64)
  obtain ⟨h190,l191⟩ := l190.writeReg (j:=191) e .x6 (18446744073709551615#64) rfl (by decide) rfl ex190
  have r190 : Recorded c (event c.base 190) m190 m191 := h190.recorded rfl
  have lhs191 : m191.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs191 : m191.regs.get? .x6 = some ((18446744073709551615#64)) := by
    simp (disch := decide) only [m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br191 := branch191 e l191 lhs191 rhs191
  dsimp only at br191
  have test191 : ¬((g.head) = (18446744073709551615#64)) := by rw [headEq]; exact headNe
  erw [if_neg test191] at br191
  let m192 := proceed c.base 191 m191
  obtain ⟨h191,l192⟩ := l191.fall (j:=192) e rfl br191
  have r191 : Recorded c (event c.base 191) m191 m192 := h191.recorded rfl
  have ptr192 : m192.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ok192 : c.readable ((c.buffers.stream c.q)+64) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 64 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read192 : loadWord p m192 ((c.buffers.stream c.q)+64) = g.credit := by
    rw [sameRead p (show m192.mem = t.mem from rfl)]
    exact md.credit
  let m193 := advanceRegister c.base 192 m192 .x6 (g.credit)
  obtain ⟨h192,l193⟩ := l192.load (j:=193) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+64) (word:=g.credit) e
    (.Regidx 18) (.Regidx 6) 64 .x6 id rfl ok192 (alignRead e ok192) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr192))
    read192 put6 rfl (by decide) rfl
  have r192 : Recorded c (event c.base 192 (some ((c.buffers.stream c.q)+64,8))) m192 m193 := by
    apply h192.recorded
    change event c.base 192 ((m192.regs.get? .x18).map (fun y => (y + (64#64),8))) = _
    rw [ptr192]; rfl
  have lhs193 : m193.regs.get? .x6 = some ((g.credit)) := by
    simp (disch := decide) only [m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br193 := branch193 e l193 lhs193
  dsimp only at br193
  have test193 : ¬((g.credit) = 0#64) := cond.1
  erw [if_neg test193] at br193
  let m194 := proceed c.base 193 m193
  obtain ⟨h193,l194⟩ := l193.fall (j:=194) e rfl br193
  have r193 : Recorded c (event c.base 193) m193 m194 := h193.recorded rfl
  have lhs194 : m194.regs.get? .x20 = some ((c.actions+c.q.skip+c.q.capacity)) := by
    simp (disch := decide) only [m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs194 : m194.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex194 := Observed.RISCV64.execute_sub (prepared c.base 194 m194) _ (.Regidx 19) (.Regidx 20) (.Regidx 7) _ _
    (reg20 _ _ ((prepare_read (by decide)).trans lhs194)) (reg19 _ _ ((prepare_read (by decide)).trans rhs194)) (put7 _ _)
  let m195 := advanceRegister c.base 194 m194 .x7 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))
  obtain ⟨h194,l195⟩ := l194.writeReg (j:=195) e .x7 ((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) rfl (by decide) rfl ex194
  have r194 : Recorded c (event c.base 194) m194 m195 := h194.recorded rfl
  have ex195 := Observed.RISCV64.execute_addi (prepared c.base 195 m195) _ (.Regidx 0) (.Regidx 28) 13 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 195 m195) = .ok 0#64 _ from rfl) (put28 _ _)
  let m196 := advanceRegister c.base 195 m195 .x28 (13#64)
  obtain ⟨h195,l196⟩ := l195.writeReg (j:=196) e .x28 (13#64) rfl (by decide) rfl ex195
  have r195 : Recorded c (event c.base 195) m195 m196 := h195.recorded rfl
  have lhs196 : m196.regs.get? .x7 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
    simp (disch := decide) only [m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs196 : m196.regs.get? .x28 = some ((13#64)) := by
    simp (disch := decide) only [m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have br196 := branch196 e l196 lhs196 rhs196
  dsimp only at br196
  have test196 : (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((13#64)).toNat := by rw [gap]; exact cond.2
  erw [if_pos test196] at br196
  let m318 := redirect c.base 196 318 m196
  obtain ⟨h196,l318⟩ := l196.taken (j:=318) e br196
  have r196 : Recorded c (event c.base 196) m196 m318 := h196.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.dataFull h xs,g⟩) m318 :=
    r189 (r190 (r191 (r192 (r193 (r194 (r195 (r196 (.done _))))))))
  have regs : registers c m318 (Edge.dst c.q ⟨.dataFull h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m318,⟨m318,seg,rfl⟩,f.same l318.stable rfl,?_,l318.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) agree rfl
  · simp (disch := decide) only [m318,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
