import Proofs.HandleRISCV64Steps
import Proofs.OnAcceptedRISCV64Row
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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


def computePath (c : Call) : List Observation := [event c.base 53,
  event c.base 54,
  event c.base 55,
  event c.base 56,
  event c.base 57]


theorem compute (e : Boundary c p s) (l : Live c p s t 53) (nz : offset c.q ≠ 0)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (32#64))
    (x6 : t.regs.get? .x6 = some (header c.q))
    (x7 : t.regs.get? .x7 = some (0x1b1fb1fb2#64))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q - word (OnAccepted.start c.q)))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (computePath c) u ∧ Live c p s u 58 ∧ u.mem = t.mem ∧
      u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (32#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x17 = some (c.q.token) ∧
      u.regs.get? .x13 = some (handle c.q) := by
  let m53 := t
  have l53 := l
  have lhs53 : m53.regs.get? .x13 = some (offset c.q - word (OnAccepted.start c.q)) := by
    simp (disch := decide) only [m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have rhs53 : m53.regs.get? .x7 = some (0x1b1fb1fb2#64) := by
    simp (disch := decide) only [m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex53 := ShellSize.RISCV64.execute_multiply (prepared c.base 53 m53) (.Regidx 13) (.Regidx 7) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs53)) (reg7 _ _ ((prepare_read (by decide)).trans rhs53)) (put13 _ _)
  let m54 := advanceRegister c.base 53 m53 .x13 ((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x13 ((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have src54 : m54.regs.get? .x13 = some ((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) := by
    simp (disch := decide) only [m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex54 := Handle.RISCV64.execute_slli (prepared c.base 54 m54) _ (.Regidx 13) (.Regidx 13) 27 ((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) (.inl rfl)
    (reg13 _ _ ((prepare_read (by decide)).trans src54)) (put13 _ _)
  let m55 := advanceRegister c.base 54 m54 .x13 (((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x13 (((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have src55 : m55.regs.get? .x13 = some (((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27) := by
    simp (disch := decide) only [m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex55 := Handle.RISCV64.execute_srli (prepared c.base 55 m55) _ (.Regidx 13) (.Regidx 13) (((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27)
    (reg13 _ _ ((prepare_read (by decide)).trans src55)) (put13 _ _)
  let m56 := advanceRegister c.base 55 m55 .x13 ((((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x13 ((((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have src56 : m56.regs.get? .x6 = some (header c.q) := by
    simp (disch := decide) only [m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex56 := Slot.RISCV64.execute_slli (prepared c.base 56 m56) _ (.Regidx 6) (.Regidx 6) (header c.q)
    (reg6 _ _ ((prepare_read (by decide)).trans src56)) (put6 _ _)
  let m57 := advanceRegister c.base 56 m56 .x6 ((header c.q) <<< 32)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x6 ((header c.q) <<< 32) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have lhs57 : m57.regs.get? .x13 = some ((((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64) <<< 27) >>> 32) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have rhs57 : m57.regs.get? .x6 = some (header c.q <<< 32) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]
  have ex57 := Room.RISCV64.execute_or (prepared c.base 57 m57) _ (.Regidx 13) (.Regidx 6) (.Regidx 13) _ _
    (reg13 _ _ ((prepare_read (by decide)).trans lhs57)) (reg6 _ _ ((prepare_read (by decide)).trans rhs57)) (put13 _ _)
  have pack := encode e.valid nz
  unfold Handle.machineValue at pack
  rw [shifted,show (((offset c.q - word (OnAccepted.start c.q)) * 0x1b1fb1fb2#64).extractLsb' 5 32).setWidth 64 ||| (header c.q <<< 32) = handle c.q from pack] at ex57
  let m58 := advanceRegister c.base 57 m57 .x13 (handle c.q)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x13 (handle c.q) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  refine ⟨m58,r53 (r54 (r55 (r56 (r57 (.done _))))),l58,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m58,m57,m56,m55,m54,m53,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x6,x7,x12,x13,x14,x15,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
