import Proofs.McShiftRISCV64Start
import Proofs.McShiftRISCV64Read
import Proofs.McShiftRISCV64Transfer
import Proofs.SeenTailRISCV64Steps
import Proofs.ShellRoomRISCV64Steps
noncomputable section
namespace Libp2p.McShift.RISCV64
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


theorem counted (e : Boundary c p s) {m : Machine} (h : Ready c p s t 3 m)
    (st : Saved c p s m) {v : Word} (num : loadWord p m c.count = v) :
    ∃ u, Segment c.base c.caller t (inspectCount c) u ∧
      Ready c p s u (if v = 0#64 then 32 else 6) m ∧ u.regs.get? .x10 = some c.state ∧
        u.regs.get? .x14 = some v := by
  obtain ⟨l3,sp,mem⟩ := h
  let m3 := t
  have ptr3 : m3.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m3,go_other,advance_other,advance_known,sp]
  have ok3 : c.readable (c.frame+8) 8 := ⟨rfl,.inl (.inr (.inl rfl))⟩
  have read3 : loadWord p m3 (c.frame+8) = c.state := by
    have same : m3.mem = m.mem := mem
    rw [sameRead p same]
    exact pop1 e st
  let m4 := advanceRegister c.base 3 m3 .x10 (c.state)
  obtain ⟨h3,l4⟩ := l3.load (j:=4) (ptr:=c.frame) (a:=c.frame+8) (word:=c.state) e
    (.Regidx 2) (.Regidx 10) 8 .x10 id rfl ok3 (alignRead e ok3) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3)) read3 put10 rfl (by decide) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+8,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (8#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m4,m3,go_other,advance_other,advance_known,sp]
  have ok4 : c.readable (c.count) 8 := ⟨rfl,.inr (.inl rfl)⟩
  have read4 : loadWord p m4 (c.count) = v := by
    have same : m4.mem = m.mem := mem
    rw [sameRead p same]
    exact num
  let m5 := advanceRegister c.base 4 m4 .x14 (v)
  obtain ⟨h4,l5⟩ := l4.load (j:=5) (ptr:=c.state) (a:=c.count) (word:=v) e
    (.Regidx 10) (.Regidx 14) 1552 .x14 id rfl ok4 (alignRead e ok4) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr4)) read4 put14 rfl (by decide) rfl
  have r4 : Recorded c (event c.base 4 (some (c.count,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x10).map (fun y => (y + (1552#64),8))) = _
    rw [ptr4]; rfl
  have v5 : m5.regs.get? .x14 = some v := advance_known _ _ _ _ _ (by decide)
  let m6 := go c.base 5 32 m5 (v = 0#64)
  obtain ⟨h5,l6⟩ := l5.choose (j:=32) (k:=6) e rfl (v = 0#64)
    (branch5 e l5 v5)
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  refine ⟨m6,r3 (r4 (r5 (.done _))),⟨l6,?_,(go_mem _ _ _ _ _).trans mem⟩,?_,?_⟩
  all_goals simp (disch := decide) only [m6,m5,m4,m3,go_other,advance_other,advance_known,sp]

end Libp2p.McShift.RISCV64
