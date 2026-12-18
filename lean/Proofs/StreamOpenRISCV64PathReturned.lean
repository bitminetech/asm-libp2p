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


theorem stepReturned (e : Boundary c p s)  (l100 : Live c p s t 100) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (returnedPath c) u ∧ Live c p s u 105 ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m100 := t
  let m101 := redirect c.base 100 105 m100
  obtain ⟨h100,l101⟩ := jump100 e l100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  refine ⟨m101,r100 (.done _),l101,mem,?_⟩
  · simp (disch := decide) only [m101,m100,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
