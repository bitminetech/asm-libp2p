import Proofs.OnDialRISCV64Start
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



theorem small (e : Boundary c p s) (l : Live c p s t 25)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q)))
    (x17 : t.regs.get? .x17 = some (c.q.token)) :
    ∃ u, SegmentAt c t (smallPath c) u ∧ Live c p s u (if room c.q < 32 then 94 else 27) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (32#64) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) ∧
      u.regs.get? .x17 = some (c.q.token) := by
  let m25 := t
  have l25 := l
  have ex25 := Observed.RISCV64.execute_addi (prepared c.base 25 m25) _ (.Regidx 0) (.Regidx 5) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 25 m25) = .ok 0#64 _ from rfl) (put5 _ _)
  let m26 := advanceRegister c.base 25 m25 .x5 (32#64)
  obtain ⟨h25,l26⟩ := l25.writeReg (j:=26) e .x5 (32#64) rfl (by decide) rfl ex25
  have r25 : Recorded c (event c.base 25) m25 m26 := h25.recorded rfl
  have bl : m26.regs.get? .x16 = some (word (room c.q)) := by
    simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]
  have br : m26.regs.get? .x5 = some (32#64) := by
    simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]
  have cond := branch26 e l26 bl br
  dsimp only at cond
  rw [roomNat e.valid,show (32#64).toNat = 32 from rfl] at cond
  let m27 := go c.base 26 94 m26 (room c.q < 32)
  obtain ⟨h26,l27⟩ := l26.choose (j:=94) (k:=27) e rfl (room c.q < 32) cond
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  refine ⟨m27,r25 (r26 (.done _)),l27,go_mem _ _ _ _ _,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x12,x14,x15,x16,x17,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
