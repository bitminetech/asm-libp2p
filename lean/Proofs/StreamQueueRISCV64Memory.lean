import Proofs.IdxFindRISCV64Ops
import Proofs.ConnHandleRISCV64Registers
import Proofs.StreamQueueRISCV64Boundary
import Proofs.StreamQueueReference
import Proofs.ShellPollSetRISCV64Boundary

noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem wordOwned (_e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, c.owned (address a j) := by
  intro j hj
  rcases ok with loc|⟨nz,h⟩
  · exact .inl ⟨_,loc,j,hj,rfl⟩
  refine .inr (.inr ⟨nz,?_⟩)
  rcases h with rfl|rfl|rfl
  · exact .inl ⟨j,hj,rfl⟩
  · exact .inr (.inl ⟨j,hj,rfl⟩)
  · exact .inr (.inr (.inl ⟨j,hj,rfl⟩))

theorem ordinaryWord (e : Boundary c p s) {a : Address} (ok : c.writable a) :
    ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j) := by
  intro j hj
  exact (congrArg p.ordinary (e.contiguous a ok j hj)).mp (e.ordinary _ (wordOwned e ok j hj))

end Libp2p.StreamQueue.RISCV64
