import Proofs.MplexEmitRISCV64Restore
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
variable {m n : Machine} {rs : List Record} {z : Spot}

theorem step_leave (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.leave,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k19,k20,k21,k22,k25,k26,ext⟩ := cur
  change t.regs.get? .x19 = some (c.buffers.pos c.q g) at k19
  have l149 : Live c p s t 149 := f.live e pc
  let m149 := t
  have valid : Ready c.q g := e.valid _ _ path
  have ptr149 : m149.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val149 : m149.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  let m150 := storeAdvanced p c.base 149 m149 ((c.buffers.stream c.q)+24) (g.flags)
  have ok149 : c.writable ((c.buffers.stream c.q)+24) := .inr (.inr ⟨_,(streamField valid 24 (by decide) (by decide)),by simp [Call.buffers,Addresses.pos,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h149,l150⟩ := l149.store (j:=150) (word:=g.flags) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+24) e
    (.Regidx 21) (.Regidx 18) 24 rfl ok149 (alignWrite e ok149) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr149))
    (reg21 _ _ ((prepare_read (by decide)).trans val149)) rfl
  have r149 : Recorded c (event c.base 149 (some ((c.buffers.stream c.q)+24,8))) m149 m150 := by
    apply h149.recorded
    change event c.base 149 ((m149.regs.get? .x18).map (fun y => (y + (24#64),8))) = _
    rw [ptr149]; rfl
  have prior149 : Delta p c.rest t m149 := (Delta.refl p c.rest t).same rfl
  have delta149 : Delta p c.rest t m150 :=
    (Delta.set e prior149 ok149 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (streamField valid 24 (by decide) (by decide)); simpa [Call.buffers,Addresses.pos,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (g.flags)).same rfl
  have lhs150 : m150.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have rhs150 : m150.regs.get? .x9 = some ((c.actions+c.q.skip)) := by
    simp (disch := decide) only [m150,m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  have ex150 := Observed.RISCV64.execute_sub (prepared c.base 150 m150) _ (.Regidx 9) (.Regidx 19) (.Regidx 5) _ _
    (reg19 _ _ ((prepare_read (by decide)).trans lhs150)) (reg9 _ _ ((prepare_read (by decide)).trans rhs150)) (put5 _ _)
  let m151 := advanceRegister c.base 150 m150 .x5 ((c.buffers.pos c.q g) - (c.actions+c.q.skip))
  obtain ⟨h150,l151⟩ := l150.writeReg (j:=151) e .x5 ((c.buffers.pos c.q g) - (c.actions+c.q.skip)) rfl (by decide) rfl ex150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have countEq : c.buffers.pos c.q g - (c.actions+c.q.skip) = g.used := by
    simp only [Addresses.pos,Call.buffers,Cursor.pos]; bv_omega
  have ptr151 : m151.regs.get? .x26 = some (c.receipt) := by
    simp (disch := decide) only [m151,m150,m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26,Addresses.pos,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val151 : m151.regs.get? .x5 = some (g.used) := by
    rw [← countEq]
    simp (disch := decide) only [m151,m150,m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  let m152 := storeAdvanced p c.base 151 m151 (c.receipt) (g.used)
  have ok151 : c.writable (c.receipt) := .inr (.inl ⟨0,by decide,by decide,by simp [word]⟩)
  obtain ⟨h151,l152⟩ := l151.store (j:=152) (word:=g.used) (ptr:=c.receipt) (a:=c.receipt) e
    (.Regidx 5) (.Regidx 26) 0 rfl ok151 (alignWrite e ok151) (BitVec.add_zero _)
    (reg26 _ _ ((prepare_read (by decide)).trans ptr151))
    (reg5 _ _ ((prepare_read (by decide)).trans val151)) rfl
  have r151 : Recorded c (event c.base 151 (some (c.receipt,8))) m151 m152 := by
    apply h151.recorded
    change event c.base 151 ((m151.regs.get? .x26).map (fun y => (y + (0#64),8))) = _
    rw [ptr151]; simp
  have prior151 : Delta p c.rest t m151 := delta149.same rfl
  have delta151 : Delta p c.rest t m152 :=
    (Delta.set e prior151 ok151 (receiptWord e) (g.used)).same rfl
  have next : Frame c p s m152 := f.more e l152.stable delta151
  have sp152 : m152.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m152,m151,m150,m149,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k19,k20,k21,k22,k25,k26] <;> rfl
  obtain ⟨post,tail,final,mem⟩ := restore e g next l152 sp152
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.receipt c.q ⟨.leave,g⟩) post :=
    r149 (r150 (r151 tail))
  refine ⟨post,⟨post,seg,rfl⟩,final,?_⟩
  rw [modelMove c p s _ _ ok rfl]
  simp only [edits,writer]
  exact Delta.same (P:=c.scratch) ((agree.word ((c.buffers.stream c.q)+24) (g.flags)).word (c.receipt) (g.used)) mem

end Libp2p.MplexEmit.RISCV64
