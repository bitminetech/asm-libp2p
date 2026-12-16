import Proofs.SeenExpireRISCV64Recorded
import Proofs.SeenFindTransport
import Proofs.SeenDropTailRISCV64Equal
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 := by
  rcases ok with (rfl|rfl|rfl|rfl|rfl)|rfl
  · exact frame_aligned e.stackAligned
  · exact aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)
  · exact aligned_offset _ 16 (frame_aligned e.stackAligned) (by decide)
  · exact aligned_offset _ 24 (frame_aligned e.stackAligned) (by decide)
  · exact aligned_offset _ 32 (frame_aligned e.stackAligned) (by decide)
  · exact aligned_offset _ 8 e.inputAligned (by decide)

theorem alignRead (e : Boundary c p s) {x : Address} (ok : c.readable x 8) : x.toNat % 8 = 0 := by
  rcases ok.2 with w|rfl|rfl|rfl|rfl|rfl|⟨i,_,al,rfl⟩
  · exact alignWrite e w
  · exact e.layout.aligned.2.2.2
  · exact aligned_offset _ 24 e.inputAligned (by decide)
  · exact aligned_offset _ 32 e.inputAligned (by decide)
  · exact aligned_offset _ 40 e.inputAligned (by decide)
  · exact aligned_offset _ 48 e.inputAligned (by decide)
  exact aligned_offset _ i e.layout.aligned.2.2.1 al

open SeenFind (AtByte)

theorem framePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ 48) {x : Address}
    (ha : AtByte (c.frame+word i) 8 x) : c.localMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  change c.localMem.Contains (address (address c.frame i) j)
  unfold address word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show i+j < 48 by omega)


end Libp2p.SeenExpire.RISCV64
