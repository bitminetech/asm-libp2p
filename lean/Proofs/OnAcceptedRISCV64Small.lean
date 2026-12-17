import Proofs.OnAcceptedRISCV64Start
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



theorem small (e : Boundary c p s) (l : Live c p s t 22)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (smallPath c) u ∧ Live c p s u (if room c.q < 24 then 68 else 24) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (24#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  let m22 := t
  have l22 := l
  have ex22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22) _ (.Regidx 0) (.Regidx 5) 24 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 22 m22) = .ok 0#64 _ from rfl) (put5 _ _)
  let m23 := advanceRegister c.base 22 m22 .x5 (24#64)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (24#64) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have bl : m23.regs.get? .x16 = some (word (room c.q)) := by
    simp (disch := decide) only [m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]
  have br : m23.regs.get? .x5 = some (24#64) := by
    simp (disch := decide) only [m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]
  have cond := branch23 e l23 bl br
  dsimp only at cond
  rw [roomNat e.valid,show (24#64).toNat = 24 from rfl] at cond
  let m24 := go c.base 23 68 m23 (room c.q < 24)
  obtain ⟨h23,l24⟩ := l23.choose (j:=68) (k:=24) e rfl (room c.q < 24) cond
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  refine ⟨m24,r22 (r23 (.done _)),l24,go_mem _ _ _ _ _,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m24,m23,m22,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]

end Libp2p.OnAccepted.RISCV64
