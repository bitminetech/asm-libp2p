import Proofs.OnOpenStreamRISCV64Ranges
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepCheckRoom (e : Boundary c p s)  (l75 : Live c p s t 75) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (ShellEvent.status (action c.q))) :
    ∃ u, Segment c.base c.caller t (checkRoomPath c) u ∧ Live c p s u (if ShellEvent.status (action c.q) ≠ 0#64 then 87 else 76) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m75 := t
  have bl : m75.regs.get? .x10 = some (ShellEvent.status (action c.q)) := by
    simp (disch := decide) only [m75,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl
  let m76 := go c.base 75 87 m75 (ShellEvent.status (action c.q) ≠ 0#64)
  obtain ⟨h75,l76⟩ := l75.choose (j:=87) (k:=76) e rfl (ShellEvent.status (action c.q) ≠ 0#64) (branch75 e l75 bl)
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  refine ⟨m76,r75 (.done _),l76,(go_mem _ 75 87 m75 (ShellEvent.status (action c.q) ≠ 0#64)).trans mem,?_⟩
  · simp (disch := decide) only [m76,m75,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterAllocate_other,enterCopy_other,enterAttempt_other,enterNotify_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.OnOpenStream.RISCV64
