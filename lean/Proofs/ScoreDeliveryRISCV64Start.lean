import Proofs.ScoreDeliveryRISCV64Control
import Proofs.ScoreDeliveryRISCV64Found
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



structure StateAt (c : Call) (p : Mapping) (s t : Machine) (i : Fin 80) (m : Machine) (f : Controls) (mask : Word) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : Frame c p m t
  ctl : controls t = f
  slots : Slots c p t mask

def maskOf (c : Call) := c.q.membership &&& 2

theorem beginScoring (e : Boundary c p s) (h : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (start c) u ∧
      StateAt c p s u (if c.q.first = 0#64 then 68 else 36) s (controls s) (maskOf c) ∧
      u.regs.get? .x10 = some (cell c.state c.q) ∧ u.regs.get? .x16 = some (topicSlot c.state c.q) := by
  obtain ⟨l28,mem,sp,link,fc,topic,cell0,first,mask⟩ := h
  let m28 := t
  have input : (prepared c.base 28 t).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact sp
  have ex := execute_stack_adjust (prepared c.base 28 t) c.stack (-64#12) input
  have adjust : c.stack + (-64#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m29 := advanceRegister c.base 28 t .x2 c.frame
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x2 c.frame rfl (by decide) rfl ex
  have r28 : Recorded c (event c.base 28) t m29 := h28.recorded rfl
  have ptr29 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have val29 : m29.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have ok29 : c.writable (c.frame) := (.inl (.inl rfl))
  let m30 := storeAdvanced p c.base 29 m29 (c.frame) (c.caller)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (word:=c.caller) (ptr:=c.frame) (a:=c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl ok29 (alignWrite e ok29) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr29)) (read_x1 _ _ ((prepare_read (by decide)).trans val29)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [ptr29]; simp
  have ptr30 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have val30 : m30.regs.get? .x10 = some (cell c.state c.q) := by
    simp (disch := decide) only [m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have ok30 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+8) (cell c.state c.q)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (word:=cell c.state c.q) (ptr:=c.frame) (a:=c.frame+8) e
    (.Regidx 10) (.Regidx 2) 8 rfl ok30 (alignWrite e ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr30)) (reg10 _ _ ((prepare_read (by decide)).trans val30)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+8,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map (fun x => (x + 8#64,8))) = _
    rw [ptr30]; rfl
  have ptr31 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have val31 : m31.regs.get? .x16 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have ok31 : c.writable (c.frame+16) := (.inl (.inr (.inr (.inl rfl))))
  let m32 := storeAdvanced p c.base 31 m31 (c.frame+16) (topicSlot c.state c.q)
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (word:=topicSlot c.state c.q) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 16) (.Regidx 2) 16 rfl ok31 (alignWrite e ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr31)) (reg16 _ _ ((prepare_read (by decide)).trans val31)) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+16,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map (fun x => (x + 16#64,8))) = _
    rw [ptr31]; rfl
  have ptr32 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have val32 : m32.regs.get? .x13 = some (c.q.membership &&& 2) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have ok32 : c.writable (c.frame+24) := (.inl (.inr (.inr (.inr (.inl rfl)))))
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+24) (c.q.membership &&& 2)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (word:=c.q.membership &&& 2) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 13) (.Regidx 2) 24 rfl ok32 (alignWrite e ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr32)) (reg13 _ _ ((prepare_read (by decide)).trans val32)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map (fun x => (x + 24#64,8))) = _
    rw [ptr32]; rfl
  let m34 := advanceRegister c.base 33 m33 .x14 (1#64)
  have ex33 := Observed.RISCV64.execute_addi (prepared c.base 33 m33)
    _ (.Regidx 0) (.Regidx 14) (1) (0)
    rfl (put14 _ _)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x14 (1#64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ptr34 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have val34 : m34.regs.get? .x14 = some (1#64) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  have ok34 : c.writable (c.frame+48) := (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+48) (1#64)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (word:=1#64) (ptr:=c.frame) (a:=c.frame+48) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok34 (alignWrite e ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr34)) (reg14 _ _ ((prepare_read (by decide)).trans val34)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+48,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map (fun x => (x + 48#64,8))) = _
    rw [ptr34]; rfl
  have test35 : m35.regs.get? .x12 = some (c.q.first) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask]
  let m36 := go c.base 35 68 m35 (c.q.first = 0#64)
  obtain ⟨h35,l36⟩ := l35.choose (j:=68) (k:=36) e rfl (c.q.first = 0#64) (branch35 e l35 test35)
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have eq : m36.mem = (saved c p s).mem := by
    rw [go_mem]
    change (saved c p t).mem = _
    unfold saved
    repeat' apply storeEq
    exact mem
  refine ⟨m36,r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _)))))))),⟨l36,?_,(savedFrame e).same eq,?_,(savedSlots e).same eq⟩,?_,?_⟩
  all_goals simp (disch := decide) only [controls,m36,m35,m34,m33,m32,m31,m30,m29,m28,go_other,advance_other,advance_known,store_other,proceeded,redirected,sp,link,topic,cell0,first,mask] <;> exact fc

end Libp2p.ScoreDelivery.RISCV64
