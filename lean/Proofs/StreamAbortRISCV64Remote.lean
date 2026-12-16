import Proofs.StreamAbortRISCV64Called
noncomputable section
namespace Libp2p.StreamAbort.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem stepRemote (e : Boundary c p s) (d : Args c p s t)
    (b13 : c.q.kind ≠ 3)
    (b21 : ¬(c.q.kind ≠ 0))
    (b23 : flags c.q &&& 1 = 0) :
    ∃ u, Segment c.base c.caller t (suffixPath c) u ∧ Called c p s u := by
  let m21 := t
  have l21 := d.live
  rw [if_pos b13] at l21
  have left21 : m21.regs.get? .x15 = some (c.q.kind) := by
    simp (disch := decide) only [m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m22 := proceed c.base 21 m21
  have ex21 := branch21 e l21 left21
  dsimp only at ex21
  erw [if_neg b21] at ex21
  obtain ⟨h21,l22⟩ := l21.fall (j:=22) e rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have src22 : m22.regs.get? .x14 = some (flags c.q) := by
    simp (disch := decide) only [m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have ex22 := ShellSize.RISCV64.execute_andi (prepared c.base 22 m22) _ (.Regidx 14) (.Regidx 7) 1 _
    (reg14 _ _ ((prepare_read (by decide)).trans src22)) (put7 _ _)
  let m23 := advanceRegister c.base 22 m22 .x7 (flags c.q &&& 1)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x7 (flags c.q &&& 1) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have left23 : m23.regs.get? .x7 = some (flags c.q &&& 1) := by
    simp (disch := decide) only [m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  let m37 := redirect c.base 23 37 m23
  have ex23 := branch23 e l23 left23
  dsimp only at ex23
  erw [if_pos b23] at ex23
  obtain ⟨h23,l37⟩ := l23.taken (j:=37) e ex23
  have r23 : Recorded c (event c.base 23) m23 m37 := h23.recorded rfl
  have path : suffixPath c = pathRemote c := by
    unfold suffixPath
    grind
  have how : delivery c.q = .silent := by
    unfold delivery notice
    grind
  have eq : m37.mem = (pending c p s).mem := by
    rw [pending,emit,how]
    exact d.mem
  have changes : Delta p c.edits (spills c p s) m37 := (Delta.refl p c.edits (spills c p s)).same d.mem
  have sp : m37.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m37,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have x : m37.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m37,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  have y : m37.regs.get? .x11 = some c.request := by
    simp (disch := decide) only [m37,m23,m22,m21,advance_other,advance_known,store_other,proceeded,redirected,d.x2,d.x10,d.x11,d.x12,d.x13,d.x14,d.x15,d.x16,d.x17,d.x5,d.x6]
  obtain ⟨r37,done⟩ := dispatch e l37 sp x y eq changes
  rw [path]
  exact ⟨_,r21 (r22 (r23 (r37 (.done _)))),done⟩

end Libp2p.StreamAbort.RISCV64
