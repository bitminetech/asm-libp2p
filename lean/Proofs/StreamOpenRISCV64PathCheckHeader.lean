import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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

variable {m n : Machine}


theorem stepCheckHeader (e : Boundary c p s)  (l47 : Live c p s t 47) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (StreamMsOut.status (hello c.q))) :
    ∃ u, Segment c.base c.caller t (checkHeaderPath c) u ∧ Live c p s u (if StreamMsOut.status (hello c.q) ≠ 0#64 then 54 else 48) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m47 := t
  have bl : m47.regs.get? .x10 = some (StreamMsOut.status (hello c.q)) := by
    simp (disch := decide) only [m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,BitVec.add_zero] <;> rfl
  let m48 := go c.base 47 54 m47 (StreamMsOut.status (hello c.q) ≠ 0#64)
  obtain ⟨h47,l48⟩ := l47.choose (j:=54) (k:=48) e rfl (StreamMsOut.status (hello c.q) ≠ 0#64) (branch47 e l47 bl)
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  refine ⟨m48,r47 (.done _),l48,(go_mem _ _ _ _ _).trans mem,?_⟩
  · simp (disch := decide) only [m48,m47,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
