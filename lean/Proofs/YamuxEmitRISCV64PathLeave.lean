import Proofs.YamuxEmitRISCV64Restore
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

theorem step_leave (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.leave,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k24,k25,k26,ext⟩ := cur
  have l318 : Live c p s t 318 := f.live e pc
  let m318 := t
  have valid : Ready c.q g := e.valid _ _ path
  have ptr318 : m318.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.pos,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val318 : m318.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m319 := storeAdvanced p c.base 318 m318 ((c.buffers.stream c.q)+24) (g.flags)
  have ok318 : c.writable ((c.buffers.stream c.q)+24) := .inr (.inr ⟨_,(streamField valid 24 (by decide) (by decide)),by simp [Call.buffers,Addresses.pos,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h318,l319⟩ := l318.store (j:=319) (word:=g.flags) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+24) e
    (.Regidx 21) (.Regidx 18) 24 rfl ok318 (alignWrite e ok318) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr318))
    (reg21 _ _ ((prepare_read (by decide)).trans val318)) rfl
  have r318 : Recorded c (event c.base 318 (some ((c.buffers.stream c.q)+24,8))) m318 m319 := by
    apply h318.recorded
    change event c.base 318 ((m318.regs.get? .x18).map (fun y => (y + (24#64),8))) = _
    rw [ptr318]; rfl
  have prior318 : Delta p c.rest t m318 := (Delta.refl p c.rest t).same rfl
  have delta318 : Delta p c.rest t m319 :=
    (Delta.set e prior318 ok318 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (streamField valid 24 (by decide) (by decide)); simpa [Call.buffers,Addresses.pos,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (g.flags)).same rfl
  have lhs319 : m319.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m319,m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have rhs319 : m319.regs.get? .x24 = some ((c.actions+c.q.skip)) := by
    simp (disch := decide) only [m319,m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  have ex319 := Observed.RISCV64.execute_sub (prepared c.base 319 m319) _ (.Regidx 24) (.Regidx 19) (.Regidx 5) _ _
    (reg19 _ _ ((prepare_read (by decide)).trans lhs319)) (reg24 _ _ ((prepare_read (by decide)).trans rhs319)) (put5 _ _)
  let m320 := advanceRegister c.base 319 m319 .x5 ((c.buffers.pos c.q g) - (c.actions+c.q.skip))
  obtain ⟨h319,l320⟩ := l319.writeReg (j:=320) e .x5 ((c.buffers.pos c.q g) - (c.actions+c.q.skip)) rfl (by decide) rfl ex319
  have r319 : Recorded c (event c.base 319) m319 m320 := h319.recorded rfl
  have countEq : c.buffers.pos c.q g - (c.actions+c.q.skip) = g.used := by
    simp only [Addresses.pos,Call.buffers,Cursor.pos]; bv_omega
  have ptr320 : m320.regs.get? .x26 = some (c.receipt) := by
    simp (disch := decide) only [m320,m319,m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26,Addresses.pos,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val320 : m320.regs.get? .x5 = some (g.used) := by
    rw [← countEq]
    simp (disch := decide) only [m320,m319,m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  let m321 := storeAdvanced p c.base 320 m320 (c.receipt) (g.used)
  have ok320 : c.writable (c.receipt) := .inr (.inl ⟨0,by decide,by decide,by simp [word]⟩)
  obtain ⟨h320,l321⟩ := l320.store (j:=321) (word:=g.used) (ptr:=c.receipt) (a:=c.receipt) e
    (.Regidx 5) (.Regidx 26) 0 rfl ok320 (alignWrite e ok320) (BitVec.add_zero _)
    (reg26 _ _ ((prepare_read (by decide)).trans ptr320))
    (reg5 _ _ ((prepare_read (by decide)).trans val320)) rfl
  have r320 : Recorded c (event c.base 320 (some (c.receipt,8))) m320 m321 := by
    apply h320.recorded
    change event c.base 320 ((m320.regs.get? .x26).map (fun y => (y + (0#64),8))) = _
    rw [ptr320]; simp
  have prior320 : Delta p c.rest t m320 := delta318.same rfl
  have delta320 : Delta p c.rest t m321 :=
    (Delta.set e prior320 ok320 (receiptWord e) (g.used)).same rfl
  have next : Frame c p s m321 := f.more e l321.stable delta320
  have sp321 : m321.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m321,m320,m319,m318,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k24,k25,k26] <;> rfl
  obtain ⟨post,tail,final,mem⟩ := restore e g next l321 sp321
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.leave,g⟩) post :=
    r318 (r319 (r320 tail))
  refine ⟨post,⟨post,seg,rfl⟩,final,?_⟩
  rw [modelMove c p s _ _ ok rfl]
  simp only [edits,writer]
  exact Delta.same (P:=c.scratch) ((agree.word ((c.buffers.stream c.q)+24) (g.flags)).word (c.receipt) (g.used)) mem

end Libp2p.YamuxEmit.RISCV64
