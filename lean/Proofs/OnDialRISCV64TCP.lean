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



theorem selectTCP (e : Boundary c p s) (l : Live c p s t 63)
    (nz : offset c.q ≠ 0) (head : loadWord p t c.row = header c.q)
    (x2 : t.regs.get? .x2 = some (c.frame))
    (x5 : t.regs.get? .x5 = some (c.row))
    (x10 : t.regs.get? .x10 = some (c.state))
    (x11 : t.regs.get? .x11 = some (c.request))
    (x12 : t.regs.get? .x12 = some (c.actions))
    (x13 : t.regs.get? .x13 = some (offset c.q))
    (x14 : t.regs.get? .x14 = some (word c.q.count))
    (x15 : t.regs.get? .x15 = some (c.dest))
    (x16 : t.regs.get? .x16 = some (word (room c.q))) :
    ∃ u, SegmentAt c t (tcpPath c) u ∧ Live c p s u (if room c.q < 56 then 92 else 66) ∧
      u.mem = t.mem ∧ u.regs.get? .x2 = some (c.frame) ∧
      u.regs.get? .x5 = some (56#64) ∧
      u.regs.get? .x6 = some (header c.q) ∧
      u.regs.get? .x10 = some (c.state) ∧
      u.regs.get? .x11 = some (c.request) ∧
      u.regs.get? .x12 = some (c.actions) ∧
      u.regs.get? .x13 = some (offset c.q) ∧
      u.regs.get? .x14 = some (word c.q.count) ∧
      u.regs.get? .x15 = some (c.dest) := by
  let m63 := t
  have l63 := l
  have ptr63 : m63.regs.get? .x5 = some (c.row) := by
    simp (disch := decide) only [m63,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]
  have ok63 : c.readable (c.row) 8 := ⟨rfl,.inl (headerW e nz)⟩
  have read63 : loadWord p m63 (c.row) = header c.q := by
    exact head
  let m64 := advanceRegister c.base 63 m63 .x6 (header c.q)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=(c.row)) (a:=c.row) (word:=header c.q) e
    (.Regidx 5) (.Regidx 6) 0 .x6 id rfl ok63 (alignRead e ok63) (BitVec.add_zero _)
    (reg5 _ _ ((prepare_read (by decide)).trans ptr63))
    read63 put6 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.row,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x5).map (fun y => (y + (0#64),8))) = _
    rw [ptr63]; simp
  have ex64 := Observed.RISCV64.execute_addi (prepared c.base 64 m64) _ (.Regidx 0) (.Regidx 5) 56 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 64 m64) = .ok 0#64 _ from rfl) (put5 _ _)
  let m65 := advanceRegister c.base 64 m64 .x5 (56#64)
  obtain ⟨h64,l65⟩ := l64.writeReg (j:=65) e .x5 (56#64) rfl (by decide) rfl ex64
  have r64 : Recorded c (event c.base 64) m64 m65 := h64.recorded rfl
  have bl : m65.regs.get? .x16 = some (word (room c.q)) := by
    simp (disch := decide) only [m65,m64,m63,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]
  have br : m65.regs.get? .x5 = some (56#64) := by
    simp (disch := decide) only [m65,m64,m63,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]
  have cond := branch65 e l65 bl br
  dsimp only at cond
  rw [roomNat e.valid,show (56#64).toNat = 56 from rfl] at cond
  let m66 := go c.base 65 92 m65 (room c.q < 56)
  obtain ⟨h65,l66⟩ := l65.choose (j:=92) (k:=66) e rfl (room c.q < 56) cond
  have r65 : Recorded c (event c.base 65) m65 m66 := h65.recorded rfl
  refine ⟨m66,r63 (r64 (r65 (.done _))),l66,go_mem _ _ _ _ _,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m66,m65,m64,m63,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterFree_other,x2,x5,x10,x11,x12,x13,x14,x15,x16,BitVec.add_zero]

end Libp2p.OnDial.RISCV64
