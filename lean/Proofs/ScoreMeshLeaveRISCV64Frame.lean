import Proofs.ScoreMeshLeaveRISCV64Recorded
import Proofs.SeenFindTransport
import Proofs.ScoreInvalidRISCV64Equal
noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem canRead {x : Address} (ok : c.writable x) : c.readable x 8 := by
  refine ⟨rfl,?_⟩
  rcases ok with a|a
  · exact .inr a
  · left;unfold Call.field;exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr a))))))))

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 := by
  exact e.aligned _ (canRead ok)

theorem alignRead (e : Boundary c p s) {x : Address} (ok : c.readable x 8) : x.toNat % 8 = 0 :=
  e.aligned _ ok

open SeenFind (AtByte)

theorem framePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ 48) {x : Address}
    (ha : AtByte (c.frame+word i) 8 x) : c.localMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  change c.localMem.Contains (address (address c.frame i) j)
  unfold address word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show i+j < 48 by omega)


end Libp2p.ScoreMeshLeave.RISCV64
