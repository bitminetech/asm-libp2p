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
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem unpackSlots (e : Boundary c p s) (m206 m207 m208 m209 m214 : Machine)
    (v0 v1 v2 v3 : Word)
    (eq0 : m207.mem = (storeWord p m206 (c.frame+112) v0).mem)
    (eq1 : m208.mem = (storeWord p m207 (c.frame+120) v1).mem)
    (eq2 : m209.mem = (storeWord p m208 (c.frame+128) v2).mem)
    (eq3 : m214.mem = (storeWord p m209 (c.frame+136) v3).mem)
    : loadWord p m214 (c.frame+112) = v0 ∧
      loadWord p m214 (c.frame+120) = v1 ∧
      loadWord p m214 (c.frame+128) = v2 ∧
      loadWord p m214 (c.frame+136) = v3 := by
  have ok206 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  have ok207 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  have ok208 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  have ok209 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  have back112 : loadWord p m214 (c.frame+112) = v0 := by
    erw [sameRead p eq3,stackAfter e _ _ ok209 112 136 (by decide) (by decide) rfl]
    erw [sameRead p eq2,stackAfter e _ _ ok208 112 128 (by decide) (by decide) rfl]
    erw [sameRead p eq1,stackAfter e _ _ ok207 112 120 (by decide) (by decide) rfl]
    rw [sameRead p eq0]
    exact latest e m206 ok206 v0
  have back120 : loadWord p m214 (c.frame+120) = v1 := by
    erw [sameRead p eq3,stackAfter e _ _ ok209 120 136 (by decide) (by decide) rfl]
    erw [sameRead p eq2,stackAfter e _ _ ok208 120 128 (by decide) (by decide) rfl]
    rw [sameRead p eq1]
    exact latest e m207 ok207 v1
  have back128 : loadWord p m214 (c.frame+128) = v2 := by
    erw [sameRead p eq3,stackAfter e _ _ ok209 128 136 (by decide) (by decide) rfl]
    rw [sameRead p eq2]
    exact latest e m208 ok208 v2
  have back136 : loadWord p m214 (c.frame+136) = v3 := by
    rw [sameRead p eq3]
    exact latest e m209 ok209 v3
  exact ⟨back112,back120,back128,back136⟩

theorem step_takeCallNo (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) (choice : ¬(g.credit < g.room c.q - 12)) :
    Progress c p s ⟨.takeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l189 : Live c p s t 189 := f.live e pc
  let m189 := t
  have queue : g.queue = h::xs := ok.1
  have cond : g.credit ≠ 0 ∧ ¬g.room c.q < 13 := ok.2
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path True.intro agree
  obtain ⟨headEq,headNe,_,_⟩ := headFacts valid queue
  have gap : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g = g.room c.q := by
    simp only [Call.buffers,Addresses.pos,Cursor.pos,Cursor.room]; bv_omega
  have gapSub : c.actions+c.q.skip+c.q.capacity - c.buffers.pos c.q g + 18446744073709551604#64 =
      g.room c.q - 12 := by rw [gap,BitVec.sub_eq_add_neg,show (-12 : Word) = 18446744073709551604#64 by decide]
  have shift : (c.buffers.pos c.q g + 12#64) &&& 7#64 = word (take c.q g h).shift := by
    rw [Addresses.pos]
    exact bodyShift e.actionAligned
  have off : c.buffers.stream c.q - c.state = word c.q.slot := by
    change c.state + word c.q.slot - c.state = _
    bv_omega
  have part : ∃ m206 : Machine,
      Segment c.base c.caller t (([189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m206 ∧
      Live c p s m206 206 ∧ m206.mem = t.mem ∧
      registers c m206 ⟨.loop,g⟩ ∧ m206.regs.get? .x2 = some c.frame ∧
      m206.regs.get? .x5 = some ((g.head)) ∧
      m206.regs.get? .x12 = some (((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64)) ∧
      m206.regs.get? .x10 = some ((((c.buffers.stream c.q) + 0#64) - c.state)) ∧
      m206.regs.get? .x6 = some ((((c.buffers.pos c.q g) + 12#64) &&& 7#64)) ∧
      m206.regs.get? .x11 = some (((c.buffers.pos c.q g) + 12#64)) := by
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
    have test196 : ¬((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))).toNat < ((13#64)).toNat) := by rw [gap]; exact cond.2
    erw [if_neg test196] at br196
    let m197 := proceed c.base 196 m196
    obtain ⟨h196,l197⟩ := l196.fall (j:=197) e rfl br196
    have r196 : Recorded c (event c.base 196) m196 m197 := h196.recorded rfl
    have src197 : m197.regs.get? .x7 = some (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g))) := by
      simp (disch := decide) only [m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex197 := Observed.RISCV64.execute_addi (prepared c.base 197 m197) _ (.Regidx 7) (.Regidx 7) 4084 _
      (reg7 _ _ ((prepare_read (by decide)).trans src197)) (put7 _ _)
    let m198 := advanceRegister c.base 197 m197 .x7 (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64)
    obtain ⟨h197,l198⟩ := l197.writeReg (j:=198) e .x7 (((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) rfl (by decide) rfl ex197
    have r197 : Recorded c (event c.base 197) m197 m198 := h197.recorded rfl
    have src198 : m198.regs.get? .x6 = some ((g.credit)) := by
      simp (disch := decide) only [m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex198 := Observed.RISCV64.execute_addi (prepared c.base 198 m198) _ (.Regidx 6) (.Regidx 12) 0 _
      (reg6 _ _ ((prepare_read (by decide)).trans src198)) (put12 _ _)
    let m199 := advanceRegister c.base 198 m198 .x12 ((g.credit) + 0#64)
    obtain ⟨h198,l199⟩ := l198.writeReg (j:=199) e .x12 ((g.credit) + 0#64) rfl (by decide) rfl ex198
    have r198 : Recorded c (event c.base 198) m198 m199 := h198.recorded rfl
    have lhs199 : m199.regs.get? .x6 = some ((g.credit)) := by
      simp (disch := decide) only [m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have rhs199 : m199.regs.get? .x7 = some ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64)) := by
      simp (disch := decide) only [m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have br199 := branch199 e l199 lhs199 rhs199
    dsimp only at br199
    have test199 : ¬(((g.credit)).toNat < ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64)).toNat) := by simpa only [gapSub,BitVec.lt_def] using choice
    erw [if_neg test199] at br199
    let m200 := proceed c.base 199 m199
    obtain ⟨h199,l200⟩ := l199.fall (j:=200) e rfl br199
    have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
    have src200 : m200.regs.get? .x7 = some ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64)) := by
      simp (disch := decide) only [m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex200 := Observed.RISCV64.execute_addi (prepared c.base 200 m200) _ (.Regidx 7) (.Regidx 12) 0 _
      (reg7 _ _ ((prepare_read (by decide)).trans src200)) (put12 _ _)
    let m201 := advanceRegister c.base 200 m200 .x12 ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64)
    obtain ⟨h200,l201⟩ := l200.writeReg (j:=201) e .x12 ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64) rfl (by decide) rfl ex200
    have r200 : Recorded c (event c.base 200) m200 m201 := h200.recorded rfl
    have src201 : m201.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
      simp (disch := decide) only [m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex201 := Observed.RISCV64.execute_addi (prepared c.base 201 m201) _ (.Regidx 18) (.Regidx 10) 0 _
      (reg18 _ _ ((prepare_read (by decide)).trans src201)) (put10 _ _)
    let m202 := advanceRegister c.base 201 m201 .x10 ((c.buffers.stream c.q) + 0#64)
    obtain ⟨h201,l202⟩ := l201.writeReg (j:=202) e .x10 ((c.buffers.stream c.q) + 0#64) rfl (by decide) rfl ex201
    have r201 : Recorded c (event c.base 201) m201 m202 := h201.recorded rfl
    have src202 : m202.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
      simp (disch := decide) only [m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex202 := Observed.RISCV64.execute_addi (prepared c.base 202 m202) _ (.Regidx 19) (.Regidx 11) 12 _
      (reg19 _ _ ((prepare_read (by decide)).trans src202)) (put11 _ _)
    let m203 := advanceRegister c.base 202 m202 .x11 ((c.buffers.pos c.q g) + 12#64)
    obtain ⟨h202,l203⟩ := l202.writeReg (j:=203) e .x11 ((c.buffers.pos c.q g) + 12#64) rfl (by decide) rfl ex202
    have r202 : Recorded c (event c.base 202) m202 m203 := h202.recorded rfl
    have ptr203 : m203.regs.get? .x10 = some ((c.buffers.stream c.q)) := by
      simp (disch := decide) only [m203,m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ok203 : c.readable ((c.buffers.stream c.q)+88) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨_,streamField valid 88 (by decide) (by decide),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
    have read203 : loadWord p m203 ((c.buffers.stream c.q)+88) = g.head := by
      rw [sameRead p (show m203.mem = t.mem from rfl)]
      exact md.head
    let m204 := advanceRegister c.base 203 m203 .x5 (g.head)
    obtain ⟨h203,l204⟩ := l203.load (j:=204) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
      (.Regidx 10) (.Regidx 5) 88 .x5 id rfl ok203 (alignRead e ok203) rfl
      (reg10 _ _ ((prepare_read (by decide)).trans ptr203))
      read203 put5 rfl (by decide) rfl
    have r203 : Recorded c (event c.base 203 (some ((c.buffers.stream c.q)+88,8))) m203 m204 := by
      apply h203.recorded
      change event c.base 203 ((m203.regs.get? .x10).map (fun y => (y + (88#64),8))) = _
      rw [ptr203]; rfl
    have lhs204 : m204.regs.get? .x10 = some (((c.buffers.stream c.q) + 0#64)) := by
      simp (disch := decide) only [m204,m203,m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have rhs204 : m204.regs.get? .x25 = some (c.state) := by
      simp (disch := decide) only [m204,m203,m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex204 := Observed.RISCV64.execute_sub (prepared c.base 204 m204) _ (.Regidx 25) (.Regidx 10) (.Regidx 10) _ _
      (reg10 _ _ ((prepare_read (by decide)).trans lhs204)) (reg25 _ _ ((prepare_read (by decide)).trans rhs204)) (put10 _ _)
    let m205 := advanceRegister c.base 204 m204 .x10 (((c.buffers.stream c.q) + 0#64) - c.state)
    obtain ⟨h204,l205⟩ := l204.writeReg (j:=205) e .x10 (((c.buffers.stream c.q) + 0#64) - c.state) rfl (by decide) rfl ex204
    have r204 : Recorded c (event c.base 204) m204 m205 := h204.recorded rfl
    have src205 : m205.regs.get? .x11 = some (((c.buffers.pos c.q g) + 12#64)) := by
      simp (disch := decide) only [m205,m204,m203,m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
    have ex205 := ShellSize.RISCV64.execute_andi (prepared c.base 205 m205) _ (.Regidx 11) (.Regidx 6) 7 _
      (reg11 _ _ ((prepare_read (by decide)).trans src205)) (put6 _ _)
    let m206 := advanceRegister c.base 205 m205 .x6 (((c.buffers.pos c.q g) + 12#64) &&& 7#64)
    obtain ⟨h205,l206⟩ := l205.writeReg (j:=206) e .x6 (((c.buffers.pos c.q g) + 12#64) &&& 7#64) rfl (by decide) rfl ex205
    have r205 : Recorded c (event c.base 205) m205 m206 := h205.recorded rfl
    refine ⟨m206,?_,l206,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · exact r189 (r190 (r191 (r192 (r193 (r194 (r195 (r196 (r197 (r198 (r199 (r200 (r201 (r202 (r203 (r204 (r205 (.done _)))))))))))))))))
    all_goals simp (disch := decide) only [registers,Edge.src,m206,m205,m204,m203,m202,m201,m200,m199,m198,m197,m196,m195,m194,m193,m192,m191,m190,m189,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> simp [Edge.src]
  obtain ⟨m206,pre,l206,mem206,⟨p9,p18,p19,p20,p21,p22,p24,p25,p26,_⟩,p2,p5,p12,p10,p6,p11⟩ := part
  have ptr206 : m206.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val206 : m206.regs.get? .x5 = some ((g.head)) := by
    simp (disch := decide) only [p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m207 := storeAdvanced p c.base 206 m206 (c.frame+112) ((g.head))
  have ok206 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h206,l207⟩ := l206.store (j:=207) (word:=(g.head)) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 5) (.Regidx 2) 112 rfl ok206 (alignWrite e ok206) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr206))
    (reg5 _ _ ((prepare_read (by decide)).trans val206)) rfl
  have r206 : Recorded c (event c.base 206 (some (c.frame+112,8))) m206 m207 := by
    apply h206.recorded
    change event c.base 206 ((m206.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr206]; rfl
  have prior206 : Delta p c.rest t m206 := (Delta.refl p c.rest t).same mem206
  have delta206 : Delta p c.rest t m207 :=
    (Delta.set e prior206 ok206 (tailWord c 112 (by decide) (by decide)) ((g.head))).same rfl
  have ptr207 : m207.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val207 : m207.regs.get? .x12 = some (((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64)) := by
    simp (disch := decide) only [m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m208 := storeAdvanced p c.base 207 m207 (c.frame+120) (((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64))
  have ok207 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h207,l208⟩ := l207.store (j:=208) (word:=((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64)) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok207 (alignWrite e ok207) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr207))
    (reg12 _ _ ((prepare_read (by decide)).trans val207)) rfl
  have r207 : Recorded c (event c.base 207 (some (c.frame+120,8))) m207 m208 := by
    apply h207.recorded
    change event c.base 207 ((m207.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr207]; rfl
  have prior207 : Delta p c.rest t m207 := delta206.same rfl
  have delta207 : Delta p c.rest t m208 :=
    (Delta.set e prior207 ok207 (tailWord c 120 (by decide) (by decide)) (((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64))).same rfl
  have ptr208 : m208.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val208 : m208.regs.get? .x10 = some ((((c.buffers.stream c.q) + 0#64) - c.state)) := by
    simp (disch := decide) only [m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m209 := storeAdvanced p c.base 208 m208 (c.frame+128) ((((c.buffers.stream c.q) + 0#64) - c.state))
  have ok208 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h208,l209⟩ := l208.store (j:=209) (word:=(((c.buffers.stream c.q) + 0#64) - c.state)) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 10) (.Regidx 2) 128 rfl ok208 (alignWrite e ok208) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr208))
    (reg10 _ _ ((prepare_read (by decide)).trans val208)) rfl
  have r208 : Recorded c (event c.base 208 (some (c.frame+128,8))) m208 m209 := by
    apply h208.recorded
    change event c.base 208 ((m208.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr208]; rfl
  have prior208 : Delta p c.rest t m208 := delta207.same rfl
  have delta208 : Delta p c.rest t m209 :=
    (Delta.set e prior208 ok208 (tailWord c 128 (by decide) (by decide)) ((((c.buffers.stream c.q) + 0#64) - c.state))).same rfl
  have ptr209 : m209.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have val209 : m209.regs.get? .x6 = some ((((c.buffers.pos c.q g) + 12#64) &&& 7#64)) := by
    simp (disch := decide) only [m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m210 := storeAdvanced p c.base 209 m209 (c.frame+136) ((((c.buffers.pos c.q g) + 12#64) &&& 7#64))
  have ok209 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h209,l210⟩ := l209.store (j:=210) (word:=(((c.buffers.pos c.q g) + 12#64) &&& 7#64)) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 6) (.Regidx 2) 136 rfl ok209 (alignWrite e ok209) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr209))
    (reg6 _ _ ((prepare_read (by decide)).trans val209)) rfl
  have r209 : Recorded c (event c.base 209 (some (c.frame+136,8))) m209 m210 := by
    apply h209.recorded
    change event c.base 209 ((m209.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr209]; rfl
  have prior209 : Delta p c.rest t m209 := delta208.same rfl
  have delta209 : Delta p c.rest t m210 :=
    (Delta.set e prior209 ok209 (tailWord c 136 (by decide) (by decide)) ((((c.buffers.pos c.q g) + 12#64) &&& 7#64))).same rfl
  have src210 : m210.regs.get? .x11 = some (((c.buffers.pos c.q g) + 12#64)) := by
    simp (disch := decide) only [m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex210 := ShellSize.RISCV64.execute_andi (prepared c.base 210 m210) _ (.Regidx 11) (.Regidx 12) 4088 _
    (reg11 _ _ ((prepare_read (by decide)).trans src210)) (put12 _ _)
  let m211 := advanceRegister c.base 210 m210 .x12 (((c.buffers.pos c.q g) + 12#64) &&& 18446744073709551608#64)
  obtain ⟨h210,l211⟩ := l210.writeReg (j:=211) e .x12 (((c.buffers.pos c.q g) + 12#64) &&& 18446744073709551608#64) rfl (by decide) rfl ex210
  have r210 : Recorded c (event c.base 210) m210 m211 := h210.recorded rfl
  have src211 : m211.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex211 := Observed.RISCV64.execute_addi (prepared c.base 211 m211) _ (.Regidx 25) (.Regidx 10) 0 _
    (reg25 _ _ ((prepare_read (by decide)).trans src211)) (put10 _ _)
  let m212 := advanceRegister c.base 211 m211 .x10 (c.state + 0#64)
  obtain ⟨h211,l212⟩ := l211.writeReg (j:=212) e .x10 (c.state + 0#64) rfl (by decide) rfl ex211
  have r211 : Recorded c (event c.base 211) m211 m212 := h211.recorded rfl
  have src212 : m212.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex212 := Observed.RISCV64.execute_addi (prepared c.base 212 m212) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src212)) (put11 _ _)
  let m213 := advanceRegister c.base 212 m212 .x11 (c.frame + 112#64)
  obtain ⟨h212,l213⟩ := l212.writeReg (j:=213) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex212
  have r212 : Recorded c (event c.base 212) m212 m213 := h212.recorded rfl
  let m214 := enterD213 c.base m213
  obtain ⟨h213,st⟩ := transferD213 e l213
  have r213 : Recorded c (event c.base 213) m213 m214 := h213.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.takeCall h xs,g⟩) m214 := by
    unfold traceAt
    rw [code,if_neg choice]
    have suf : Segment c.base c.caller m206 (([206,207,208,209,210,211,212,213] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m214 :=
      r206 (r207 (r208 (r209 (r210 (r211 (r212 (r213 (.done _))))))))
    exact pre.append suf
  have regs : registers c m214 (Edge.dst c.q ⟨.takeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (g.pos c.q) (take c.q g h))) m214 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_⟩
    · change (enterD213 c.base m213).regs.get? .x1 = some (c.base+856)
      rw [enterD213,read_put_other _ _ _ _ (by decide),read_put,linkD213]
    · change m214.regs.get? .x2 = some (c.frame)
      simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m214.regs.get? .x10 = some (c.state)
      simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m214.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · change m214.regs.get? .x12 = some (c.buffers.body (g.pos c.q))
      unfold Addresses.body
      rw [show (-8 : Word) = 18446744073709551608#64 by decide]
      simp (disch := decide) only [m214,m213,m212,m211,m210,m209,m208,m207,p2,p5,p12,p10,p6,p11,p9,p18,p19,p20,p21,p22,p24,p25,p26,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD213_other,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.body,Addresses.pos,Call.buffers] <;> rfl
    · intro recVal he; cases he
  obtain ⟨back112,back120,back128,back136⟩ := unpackSlots e m206 m207 m208 m209 m214
    (g.head) ((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64) (((c.buffers.stream c.q) + 0#64) - c.state) (((c.buffers.pos c.q g) + 12#64) &&& 7#64) rfl rfl rfl rfl
  have pack : packed (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (g.pos c.q) (take c.q g h))) (loadWord p m214) c.buffers.args := by
    have arg : c.buffers.args = c.frame+112 := rfl
    simp only [packed,Call.instanceAt,context,arg,BitVec.add_assoc,
      show (112 : Word)+8 = 120 by decide,show (112 : Word)+16 = 128 by decide,
      show (112 : Word)+24 = 136 by decide]
    rw [back112,back120,back128,back136]
    simp only [BitVec.add_zero,headEq,off,shift,gapSub]
    refine ⟨rfl,?_,rfl,True.intro⟩
    change _ = offer c.q g
    unfold offer
    exact (if_neg choice).symm
  have frameOut : Frame c p s m214 := f.more e st (delta209.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.takeCall h xs,g⟩) m214 := by
    rw [modelCall]
    have baseEq : Agree p c.scratch (model c p s rs (Edge.src ⟨.takeCall h xs,g⟩)) m206 := Delta.same (P:=c.scratch) agree mem206
    exact Delta.same (P:=c.scratch) ((((baseEq.localStore (localWord e 112 (by decide) (by decide)) ((g.head))).localStore (localWord e 120 (by decide) (by decide)) (((((c.actions+c.q.skip+c.q.capacity) - (c.buffers.pos c.q g)) + 18446744073709551604#64) + 0#64))).localStore (localWord e 128 (by decide) (by decide)) ((((c.buffers.stream c.q) + 0#64) - c.state))).localStore (localWord e 136 (by decide) (by decide)) ((((c.buffers.pos c.q g) + 12#64) &&& 7#64))) rfl
  have pos : ∀ r, (Job.consume (g.pos c.q) (take c.q g h)) = .header r → loadWord p m214 (c.buffers.args+48) = c.buffers.pos c.q g := by
    intro r eq
    cases eq
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.consume (g.pos c.q) (take c.q g h))) rfl frameOut regs args pack pos same
  exact ⟨u,⟨m214,seg,call⟩,next⟩

end Libp2p.YamuxEmit.RISCV64
