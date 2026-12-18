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


theorem stepCheckProposal (e : Boundary c p s)  (l51 : Live c p s t 51) (mem : t.mem = m.mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (StreamPropose.status c.q.offer)) :
    ∃ u, Segment c.base c.caller t (checkProposalPath c) u ∧ Live c p s u (if StreamPropose.status c.q.offer ≠ 0#64 then 54 else 52) ∧
      u.mem = m.mem ∧ u.regs.get? .x2 = some (c.frame) := by
  let m51 := t
  have bl : m51.regs.get? .x10 = some (StreamPropose.status c.q.offer) := by
    simp (disch := decide) only [m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,BitVec.add_zero] <;> rfl
  let m52 := go c.base 51 54 m51 (StreamPropose.status c.q.offer ≠ 0#64)
  obtain ⟨h51,l52⟩ := l51.choose (j:=54) (k:=52) e rfl (StreamPropose.status c.q.offer ≠ 0#64) (branch51 e l51 bl)
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  refine ⟨m52,r51 (.done _),l52,(go_mem _ _ _ _ _).trans mem,?_⟩
  · simp (disch := decide) only [m52,m51,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,k10,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
