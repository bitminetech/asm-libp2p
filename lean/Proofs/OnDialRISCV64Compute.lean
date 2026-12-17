import Proofs.HandleRISCV64Steps
import Proofs.OnDialRISCV64Fields
noncomputable section
namespace Libp2p.OnDial.RISCV64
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


def computePath (c : Call) : List Observation := [event c.base 72,
  event c.base 73,
  event c.base 74,
  event c.base 75,
  event c.base 76]


theorem compute (e : Boundary c p s) (l : Live c p s t 72) (nz : offset c.q ≠ 0)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (56#64))
    (x6 : t.regs.get? .x6 = some (header c.q))
    (x7 : t.regs.get? .x7 = some (0x1b1fb1fb2#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q - word (OnDial.start c.q)))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, SegmentAt c t (computePath c) u ∧ Live c p s u 77 ∧ u.mem = t.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (56#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x13 = some (handle c.q) := by
  let m72 := t
  have l72 := l
  have lhs72 : m72.regs.get? .x13 = some (offset c.q - word (OnDial.start c.q)) := by
    simp (disch := decide) only [m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have rhs72 : m72.regs.get? .x7 = some (0x1b1fb1fb2#64) := by
    simp (disch := decide) only [m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex72 := ShellSize.RISCV64.execute_multiply (prepared c.base 72 m72) (.Regidx 13) (.Regidx 7) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs72)) (reg7 _ _ ((prepare_read (by decide)).trans rhs72)) (put13 _ _)
  let m73 := advanceRegister c.base 72 m72 .x13 ((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x13 ((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have src73 : m73.regs.get? .x13 = some ((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) := by
    simp (disch := decide) only [m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex73 := Handle.RISCV64.execute_slli (prepared c.base 73 m73) _ (.Regidx 13) (.Regidx 13) 27 ((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) (.inl rfl)
    (reg13 _ _ ((prepare_read (by decide)).trans src73)) (put13 _ _)
  let m74 := advanceRegister c.base 73 m73 .x13 (((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x13 (((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have src74 : m74.regs.get? .x13 = some (((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27) := by
    simp (disch := decide) only [m74,m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex74 := Handle.RISCV64.execute_srli (prepared c.base 74 m74) _ (.Regidx 13) (.Regidx 13) (((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27)
    (reg13 _ _ ((prepare_read (by decide)).trans src74)) (put13 _ _)
  let m75 := advanceRegister c.base 74 m74 .x13 ((((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32)
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x13 ((((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have src75 : m75.regs.get? .x6 = some (header c.q) := by
    simp (disch := decide) only [m75,m74,m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex75 := Slot.RISCV64.execute_slli (prepared c.base 75 m75) _ (.Regidx 6) (.Regidx 6) (header c.q)
    (reg6 _ _ ((prepare_read (by decide)).trans src75)) (put6 _ _)
  let m76 := advanceRegister c.base 75 m75 .x6 ((header c.q) <<< 32)
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x6 ((header c.q) <<< 32) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have lhs76 : m76.regs.get? .x13 = some ((((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have rhs76 : m76.regs.get? .x6 = some (header c.q <<< 32) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]
  have ex76 := Room.RISCV64.execute_or (prepared c.base 76 m76) _ (.Regidx 13) (.Regidx 6) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs76)) (reg6 _ _ ((prepare_read (by decide)).trans rhs76)) (put13 _ _)
  have pack := encode e.valid nz
  unfold Handle.machineValue at pack
  rw [shifted,show (((offset c.q - word (OnDial.start c.q)) * 0x1b1fb1fb2#64).extractLsb' 5 32).setWidth 64 ||| (header c.q <<< 32) = handle c.q from pack] at ex76
  let m77 := advanceRegister c.base 76 m76 .x13 (handle c.q)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x13 (handle c.q) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  refine ⟨m77,r72 (r73 (r74 (r75 (r76 (.done _))))),l77,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m77,m76,m75,m74,m73,m72,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x11,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
