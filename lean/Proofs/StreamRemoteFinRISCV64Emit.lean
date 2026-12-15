import Proofs.ObservedRISCV64
import Proofs.StreamRemoteFinRISCV64Ready
noncomputable section
namespace Libp2p.StreamRemoteFin.RISCV64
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



theorem emit (e : Boundary c p s) (d : Ready c p s t 23 (updated c.q) s) (hf : fits c.q)
    (in15 : t.regs.get? .x15 = some (word c.q.offset + word c.q.count))
    (in16 : t.regs.get? .x16 = some (word c.q.count)) (in17 : t.regs.get? .x17 = some 24#64) :
    ∃ u, Segment c.base c.caller t [event c.base 23,event c.base 24,event c.base 25 (some (c.input,8)),event c.base 26,event c.base 27 (some (c.actions+16,8)),event c.base 28 (some (c.dst,8)),event c.base 29 (some (c.dst+8,8)),event c.base 30 (some (c.dst+16,8))] u ∧
      Ready c p s u 31 (updated c.q) (appendEOF (storeWord p) c.actions c.q s) := by
  let t23 := t
  have l23 := d.live
  have fields := e.inputs
  rw [← sameRead p d.mem] at fields
  obtain ⟨flags,kind,size,off,cnt,hd⟩ := fields
  let m23 := prepared c.base 23 t23
  have lhs23 := reg15 m23 _ ((prepare_read (by decide)).trans in15)
  have rhs23 := reg11 m23 _ ((prepare_read (by decide)).trans d.out)
  have ex23 := Observed.RISCV64.execute_add m23 _ (.Regidx 11) (.Regidx 15) (.Regidx 15) _ _ lhs23 rhs23 (put15 m23 _)
  rw [BitVec.add_comm _ c.actions,destination] at ex23
  let t24 := advanceRegister c.base 23 t23 .x15 (c.dst)
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x15 (c.dst) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  have r16at24 : t24.regs.get? .x16 = some (word c.q.count) := by
    simp (disch := decide) only [t24,advance_other,proceeded,redirected,store_other]
    exact in16
  let m24 := prepared c.base 24 t24
  have lhs24 := reg16 m24 _ ((prepare_read (by decide)).trans r16at24)
  have ex24 := Observed.RISCV64.execute_addi m24 _ (.Regidx 16) (.Regidx 16) 24 _ lhs24 (put16 m24 _)
  rw [show word c.q.count + sign_extend (m := 64) (24 : BitVec 12) = word (c.q.count+24) from counted _] at ex24
  let t25 := advanceRegister c.base 24 t24 .x16 (word (c.q.count+24))
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x16 (word (c.q.count+24)) rfl (by decide) rfl ex24
  have edge24 : Recorded c (event c.base 24) t24 t25 := h24.recorded rfl
  have r12at25 : t25.regs.get? .x12 = some (c.input) := by
    simp (disch := decide) only [t25,t24,advance_other,proceeded,redirected,store_other]
    exact (d.handle (by decide))
  let t26 := advanceRegister c.base 25 t25 .x12 (c.q.handle)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.input) (a:=c.input) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 12) 0 .x12 id rfl ⟨rfl,.inr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩ (e.inputAligned) (BitVec.add_zero _)
    (reg12 _ _ ((prepare_read (by decide)).trans r12at25)) hd put12 rfl (by decide) rfl
  have edge25 : Recorded c (event c.base 25 (some (c.input,8))) t25 t26 := by
    apply h25.recorded
    change event c.base 25 ((t25.regs.get? .x12).map (fun x => (x + 0#64,8))) = _
    rw [r12at25]; simp
  let m26 := prepared c.base 26 t26
  have ex26 := Observed.RISCV64.execute_addi m26 _ (.Regidx 0) (.Regidx 14) 14 0 rfl (put14 m26 _)
  let t27 := advanceRegister c.base 26 t26 .x14 (14#64)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x14 (14#64) rfl (by decide) rfl ex26
  have edge26 : Recorded c (event c.base 26) t26 t27 := h26.recorded rfl
  have r11at27 : t27.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t27,t26,t25,t24,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r16at27 : t27.regs.get? .x16 = some (word (c.q.count+24)) := by
    simp (disch := decide) only [t27,t26,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t28 := storeAdvanced p c.base 27 t27 (c.actions+16) (word (c.q.count+24))
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.actions) (a:=c.actions+16) (word:=word (c.q.count+24)) e
    (.Regidx 16) (.Regidx 11) 16 rfl (.inr (.inl rfl)) (aligned_offset _ 16 e.actionAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans r11at27))
    (reg16 _ _ ((prepare_read (by decide)).trans r16at27)) rfl
  have edge27 : Recorded c (event c.base 27 (some (c.actions+16,8))) t27 t28 := by
    apply h27.recorded
    change event c.base 27 ((t27.regs.get? .x11).map (fun x => (x + 16#64,8))) = _
    rw [r11at27]; rfl
  have r15at28 : t28.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t28,t27,t26,t25,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r17at28 : t28.regs.get? .x17 = some (24#64) := by
    simp (disch := decide) only [t28,t27,t26,t25,t24,advance_other,proceeded,redirected,store_other]
    exact in17
  let t29 := storeAdvanced p c.base 28 t28 (c.dst) (24#64)
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (ptr:=c.dst) (a:=c.dst) (word:=24#64) e
    (.Regidx 17) (.Regidx 15) 0 rfl (.inr (.inr ⟨hf,.inl rfl⟩)) ((destAligned e)) (BitVec.add_zero _)
    (reg15 _ _ ((prepare_read (by decide)).trans r15at28))
    (reg17 _ _ ((prepare_read (by decide)).trans r17at28)) rfl
  have edge28 : Recorded c (event c.base 28 (some (c.dst,8))) t28 t29 := by
    apply h28.recorded
    change event c.base 28 ((t28.regs.get? .x15).map (fun x => (x + 0#64,8))) = _
    rw [r15at28]; simp
  have r15at29 : t29.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t29,t28,t27,t26,t25,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r14at29 : t29.regs.get? .x14 = some (14#64) := by
    simp (disch := decide) only [t29,t28,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t30 := storeAdvanced p c.base 29 t29 (c.dst+8) (14#64)
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=c.dst) (a:=c.dst+8) (word:=14#64) e
    (.Regidx 14) (.Regidx 15) 8 rfl (.inr (.inr ⟨hf,.inr (.inl rfl)⟩)) (aligned_offset _ 8 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at29))
    (reg14 _ _ ((prepare_read (by decide)).trans r14at29)) rfl
  have edge29 : Recorded c (event c.base 29 (some (c.dst+8,8))) t29 t30 := by
    apply h29.recorded
    change event c.base 29 ((t29.regs.get? .x15).map (fun x => (x + 8#64,8))) = _
    rw [r15at29]; rfl
  have r15at30 : t30.regs.get? .x15 = some (c.dst) := by
    simp (disch := decide) only [t30,t29,t28,t27,t26,t25,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  have r12at30 : t30.regs.get? .x12 = some (c.q.handle) := by
    simp (disch := decide) only [t30,t29,t28,t27,advance_other,proceeded,redirected,store_other]
    exact (advance_known _ _ _ _ _ (by decide))
  let t31 := storeAdvanced p c.base 30 t30 (c.dst+16) (c.q.handle)
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (ptr:=c.dst) (a:=c.dst+16) (word:=c.q.handle) e
    (.Regidx 12) (.Regidx 15) 16 rfl (.inr (.inr ⟨hf,.inr (.inr rfl)⟩)) (aligned_offset _ 16 (destAligned e) (by decide)) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans r15at30))
    (reg12 _ _ ((prepare_read (by decide)).trans r12at30)) rfl
  have edge30 : Recorded c (event c.base 30 (some (c.dst+16,8))) t30 t31 := by
    apply h30.recorded
    change event c.base 30 ((t30.regs.get? .x15).map (fun x => (x + 16#64,8))) = _
    rw [r15at30]; rfl
  have r10at31 : t31.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t31,t30,t29,t28,t27,t26,t25,t24,advance_other,proceeded,redirected,store_other]
    exact d.st
  have r11at31 : t31.regs.get? .x11 = some (c.actions) := by
    simp (disch := decide) only [t31,t30,t29,t28,t27,t26,t25,t24,advance_other,proceeded,redirected,store_other]
    exact d.out
  have r13at31 : t31.regs.get? .x13 = some (updated c.q) := by
    simp (disch := decide) only [t31,t30,t29,t28,t27,t26,t25,t24,advance_other,proceeded,redirected,store_other]
    exact d.flags
  have mem27 := storeEq (t:=t27) d.mem (c.actions+16) (word (c.q.count+24)) p
  have mem28 := storeEq (t:=t28) mem27 (c.dst) (24#64) p
  have mem29 := storeEq (t:=t29) mem28 (c.dst+8) (14#64) p
  have mem30 := storeEq (t:=t30) mem29 (c.dst+16) (c.q.handle) p
  refine ⟨t31,?_,l31,r10at31,r11at31,by intro bad;exact False.elim ((by decide : ¬(31 : Fin 36).val < 25) bad),r13at31,mem30⟩
  exact edge23 (edge24 (edge25 (edge26 (edge27 (edge28 (edge29 (edge30 (.done _))))))))


end Libp2p.StreamRemoteFin.RISCV64
