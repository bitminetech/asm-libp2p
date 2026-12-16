import Proofs.SeenExpireRISCV64Start
import Proofs.SeenExpireRISCV64Read
import Proofs.SeenExpireRISCV64Transfer
import Proofs.SeenTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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


theorem counted (e : Boundary c p s) {m : Machine} (h : Ready c p s t 6 m)
    (st : Saved c p s m) {v : Word} (num : loadWord p m c.count = v) :
    ∃ u, Segment c.base c.caller t (inspectCount c) u ∧
      Ready c p s u (if v = 0#64 then 29 else 12) m ∧ Params c u ∧ u.regs.get? .x14 = some v := by
  obtain ⟨l6,sp,mem⟩ := h
  let m6 := t
  have ptr6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,go_other,advance_other,advance_known,sp]
  have ok6 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  have read6 : loadWord p m6 (c.frame+8) = c.state := by
    have same : m6.mem = m.mem := mem
    rw [sameRead p same]
    exact pop1 e st
  let m7 := advanceRegister c.base 6 m6 .x10 (c.state)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok6 (alignRead e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr6)) read6 put10 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+8,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr6]; rfl
  have ptr7 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,go_other,advance_other,advance_known,sp]
  have ok7 : c.readable (c.frame+16) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inl rfl))))⟩
  have read7 : loadWord p m7 (c.frame+16) = c.input := by
    have same : m7.mem = m.mem := mem
    rw [sameRead p same]
    exact pop2 e st
  let m8 := advanceRegister c.base 7 m7 .x11 (c.input)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.frame) (a:=c.frame+16) (word:=c.input) e
    (.Regidx 2) (.Regidx 11) 16 .x11 id rfl ok7 (alignRead e ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr7)) read7 put11 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+16,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr7]; rfl
  have ptr8 : m8.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m8,m7,m6,go_other,advance_other,advance_known,sp]
  have ok8 : c.readable (c.frame+24) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inl rfl)))))⟩
  have read8 : loadWord p m8 (c.frame+24) = c.table := by
    have same : m8.mem = m.mem := mem
    rw [sameRead p same]
    exact pop3 e st
  let m9 := advanceRegister c.base 8 m8 .x12 (c.table)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame+24) (word:=c.table) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok8 (alignRead e ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr8)) read8 put12 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+24,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr8]; rfl
  have ptr9 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,m8,m7,m6,go_other,advance_other,advance_known,sp]
  have ok9 : c.readable (c.frame+32) 8 := ⟨rfl,.inl (.inl (.inr (.inr (.inr (.inr rfl)))))⟩
  have read9 : loadWord p m9 (c.frame+32) = c.count := by
    have same : m9.mem = m.mem := mem
    rw [sameRead p same]
    exact pop4 e st
  let m10 := advanceRegister c.base 9 m9 .x13 (c.count)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+32) (word:=c.count) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok9 (alignRead e ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr9)) read9 put13 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+32,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr9]; rfl
  have ptr10 : m10.regs.get? .x13 = some (c.count) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp]
  have ok10 : c.readable (c.count) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read10 : loadWord p m10 (c.count) = v := by
    have same : m10.mem = m.mem := mem
    rw [sameRead p same]
    exact num
  let m11 := advanceRegister c.base 10 m10 .x14 (v)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.count) (a:=c.count) (word:=v) e
    (.Regidx 13) (.Regidx 14) 0 .x14 id rfl ok10 (alignRead e ok10) (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans ptr10)) read10 put14 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.count,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x13).map (fun y => (y + (0#64),8))) = _
    rw [ptr10]; simp
  have v11 : m11.regs.get? .x14 = some v := advance_known _ _ _ _ _ (by decide)
  let m12 := go c.base 11 29 m11 (v = 0#64)
  obtain ⟨h11,l12⟩ := l11.choose (j:=29) (k:=12) e rfl (v = 0#64)
    (branch11 e l11 v11)
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  refine ⟨m12,r6 (r7 (r8 (r9 (r10 (r11 (.done _)))))),⟨l12,?_,(go_mem _ _ _ _ _).trans mem⟩,⟨?_,?_,?_,?_⟩,?_⟩
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,go_other,advance_other,advance_known,sp]

end Libp2p.SeenExpire.RISCV64
