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

theorem step_synOnly (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.synOnly,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l102 : Live c p s t 102 := f.live e pc
  have cond : ¬bit g.flags 4 ∧ ¬g.room c.q < 12 := ok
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
  have test130 : (g.flags &&& 4#64) = 0#64 := by simpa [bit] using cond.1
  erw [if_pos test130] at br130
  let m134 := redirect c.base 130 134 m130
  obtain ⟨h130,l134⟩ := l130.taken (j:=134) e br130
  have r130 : Recorded c (event c.base 130) m130 m134 := h130.recorded rfl
  have src134 : m134.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex134 := ShellSize.RISCV64.execute_andi (prepared c.base 134 m134) _ (.Regidx 21) (.Regidx 21) 4089 _
    (reg21 _ _ ((prepare_read (by decide)).trans src134)) (put21 _ _)
  let m135 := advanceRegister c.base 134 m134 .x21 (g.flags &&& 18446744073709551609#64)
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x21 (g.flags &&& 18446744073709551609#64) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  have tailRun : Segment c.base c.caller m127 (([127,128,129,130,134] : List (Fin 337)).map (observation c.base c.state c.frame c.request c.actions c.receipt c.q g)) m135 :=
    r127 (r128 (r129 (r130 (r134 (.done _)))))
  have regs : registers c m135 (Edge.dst c.q ⟨.synOnly,g⟩) := by as_aux_lemma =>
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
    · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Cursor.pos,Addresses.pos,BitVec.add_assoc,BitVec.sub_eq_add_neg,Edge.dst,opened,resetCursor,finCursor,granted,afterWrite] <;> rfl
  refine ⟨m135,⟨m135,lead.append tailRun,rfl⟩,f.more e l135.stable (delta.same rfl),?_,l135.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    simp only [edits,writer]
    unfold Agree at same ⊢
    exact same
  · simp (disch := decide) only [m135,m134,m130,m129,m128,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,cp.dest,saved,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl

end Libp2p.YamuxEmit.RISCV64
