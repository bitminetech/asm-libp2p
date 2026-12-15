import Proofs.ObservedRISCV64
import Proofs.ConnSendCloseRISCV64Ready
noncomputable section
namespace Libp2p.ConnSendClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem emit (e : Boundary c p s) (d : Ready c p s t 10 (c.q.flags) s) (hc : ¬quic c.q) (hf : fits c.q)
    (in15 : t.regs.get? .x15 = some (word c.q.offset + word c.q.count))
    (in16 : t.regs.get? .x16 = some (word c.q.count)) (in17 : t.regs.get? .x17 = some 24#64) :
    ∃ u, Segment c.base c.caller t [event c.base 10,event c.base 11,event c.base 12 (some (c.input,8)),event c.base 13,event c.base 14 (some (c.actions+16,8)),event c.base 15 (some (c.dst,8)),event c.base 16 (some (c.dst+8,8)),event c.base 17 (some (c.dst+16,8)),event c.base 18,event c.base 19] u ∧
      Ready c p s u 21 (updated c.q) (appendClose (storeWord p) c.actions c.q s) := by
  let t10 := t
  have l10 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,size,off,cnt,hd⟩ := fields
  let m10 := prepared c.base 10 t10
  have lhs10 := reg15 m10 _ ((prepare_read (by decide)).trans in15)
  have rhs10 := reg11 m10 _ ((prepare_read (by decide)).trans d.out)
  have ex10 := Observed.RISCV64.execute_add m10 _ (.Regidx 11) (.Regidx 15) (.Regidx 15) _ _ lhs10 rhs10 (put15 m10 _)
  rw [BitVec.add_comm _ c.actions,destination] at ex10
  let t11 := advanceRegister c.base 10 t10 .x15 (c.dst)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (c.dst) rfl (by decide) rfl ex10
  have edge10 : Recorded c (event c.base 10) t10 t11 := h10.recorded rfl
  have r16at11 : t11.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [t11,advance_other,proceeded,redirected,store_other]
    exact in16
  let m11 := prepared c.base 11 t11
  have lhs11 := reg16 m11 _ ((prepare_read (by decide)).trans r16at11)
  have ex11 := Observed.RISCV64.execute_addi m11 _ (.Regidx 16) (.Regidx 16) 24 _ lhs11 (put16 m11 _)
  rw [show word c.q.count + sign_extend (m := 64) (24 : BitVec 12) = word (c.q.count+24) from counted _] at ex11
  let t12 := advanceRegister c.base 11 t11 .x16 (word (c.q.count+24))
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 (word (c.q.count+24)) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have r12at12 : t12.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t12,t11,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  let t13 := advanceRegister c.base 12 t12 .x12 (c.q.handle)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.input) (a:=c.input) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 12) 0 .x12 id rfl ⟨rfl,.inr (.inr (.inr (.inr (.inl rfl))))⟩ (e.inputAligned) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans r12at12)) hd put12 rfl (by decide) rfl
  have edge12 : Recorded c (event c.base 12 (some (c.input,8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [r12at12]; simp
  let m13 := prepared c.base 13 t13
  have ex13 := Observed.RISCV64.execute_addi m13 _ (.Regidx 0) (.Regidx 14) 5 0 rfl (put14 m13 _)
  let t14 := advanceRegister c.base 13 t13 .x14 (5#64)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x14 (5#64) rfl (by decide) rfl ex13
  have edge13 : Recorded c (event c.base 13) t13 t14 := h13.recorded rfl
  have r11at14 : t14.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r16at14 : t14.regs.get? .x16 = some (word (c.q.count+24)) := by
    simp (disch := decide) only [t14,t13,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t15 := storeAdvanced p c.base 14 t14 (c.actions+16) (word (c.q.count+24))
  obtain ⟨h14,l15⟩ := l14.store (j:=15) (ptr:=c.actions) (a:=c.actions+16) (word:=word (c.q.count+24)) e
    (.Regidx 16) (.Regidx 11) 16 rfl (.inr (.inl rfl)) (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at14))
    (reg16 _ _ ((prepare_read (by decide)).trans r16at14)) rfl
  have edge14 : Recorded c (event c.base 14 (some (c.actions+16,8))) t14 t15 := by
    apply h14.recorded
    change event c.base 14 ((t14.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at14]; rfl
  have r15at15 : t15.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t15,t14,t13,t12,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at15 : t15.regs.get? .x17 = some (24#64) := by
    simp (disch := decide) only [t15,t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact in17
  let t16 := storeAdvanced p c.base 15 t15 (c.dst) (24#64)
  obtain ⟨h15,l16⟩ := l15.store (j:=16) (ptr:=c.dst) (a:=c.dst) (word:=24#64) e
    (.Regidx 17) (.Regidx 15) 0 rfl (.inr (.inr ⟨hf,.inl rfl⟩)) ((destAligned e)) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans r15at15))
    (reg17 _ _ ((prepare_read (by decide)).trans r17at15)) rfl
  have edge15 : Recorded c (event c.base 15 (some (c.dst,8))) t15 t16 := by
    apply h15.recorded
    change event c.base 15 ((t15.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [r15at15]; simp
  have r15at16 : t16.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t16,t15,t14,t13,t12,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r14at16 : t16.regs.get? .x14 = some (5#64) := by
    simp (disch := decide) only [t16,t15,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t17 := storeAdvanced p c.base 16 t16 (c.dst+8) (5#64)
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.dst) (a:=c.dst+8) (word:=5#64) e
    (.Regidx 14) (.Regidx 15) 8 rfl (.inr (.inr ⟨hf,.inr (.inl rfl)⟩)) (aligned_offset _ 8 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at16))
    (reg14 _ _ ((prepare_read (by decide)).trans r14at16)) rfl
  have edge16 : Recorded c (event c.base 16 (some (c.dst+8,8))) t16 t17 := by
    apply h16.recorded
    change event c.base 16 ((t16.regs.get? .x15).map (fun x => (x + 8#64,8))) = _
    rw [r15at16]; rfl
  have r15at17 : t17.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t17,t16,t15,t14,t13,t12,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at17 : t17.regs.get? .x12 = some (c.q.handle) := by
    simp (disch := decide) only [t17,t16,t15,t14,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t18 := storeAdvanced p c.base 17 t17 (c.dst+16) (c.q.handle)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (ptr:=c.dst) (a:=c.dst+16) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 15) 16 rfl (.inr (.inr ⟨hf,.inr (.inr rfl)⟩)) (aligned_offset _ 16 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at17))
    (reg12 _ _ ((prepare_read (by decide)).trans r12at17)) rfl
  have edge17 : Recorded c (event c.base 17 (some (c.dst+16,8))) t17 t18 := by
    apply h17.recorded
    change event c.base 17 ((t17.regs.get? .x15).map (fun x => (x + 16#64,8))) = _
    rw [r15at17]; rfl
  have r13at18 : t18.regs.get? .x13 = some (c.q.flags) := by
    simp (disch := decide) only [t18,t17,t16,t15,t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.flags
  let m18 := prepared c.base 18 t18
  have lhs18 := reg13 m18 _ ((prepare_read (by decide)).trans r13at18)
  have ex18 := ShellSize.RISCV64.execute_andi m18 _ (.Regidx 13) (.Regidx 13) 3583 _ lhs18 (put13 m18 _)
  let t19 := advanceRegister c.base 18 t18 .x13 (cleared c.q)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x13 (cleared c.q) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have ex19 := jump19 e l19
  let t20 := redirect c.base 19 21 t19
  obtain ⟨h19,l20⟩ := l19.taken (j:=21) e ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r10at20 : t20.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at20 : t20.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t20,t19,t18,t17,t16,t15,t14,t13,t12,t11,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at20 : t20.regs.get? .x13 = some (cleared c.q) := by
    simp (disch := decide) only [t20,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have mem14 := storeEq (t:=t14) d.mem (c.actions+16) (word (c.q.count+24)) p
  have mem15 := storeEq (t:=t15) mem14 (c.dst) (24#64) p
  have mem16 := storeEq (t:=t16) mem15 (c.dst+8) (5#64) p
  have mem17 := storeEq (t:=t17) mem16 (c.dst+16) (c.q.handle) p
  refine ⟨t20,?_,l20,r10at20,r11at20,by intro bad;exact False.elim ((by decide : ¬(21 : Fin 24).val < 12) bad),by rw [updated,if_neg hc,if_pos hf]; exact r13at20,mem17⟩
  exact edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (.done _))))))))))


end Libp2p.ConnSendClose.RISCV64
