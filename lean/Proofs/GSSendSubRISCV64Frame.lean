import Proofs.GSRpcRISCV64Equal
import Proofs.GSPushRISCV64Equal
import Proofs.MuxRstRISCV64Boundary
import Proofs.GSSendSubRISCV64Recorded
import Requirements.GSSendSubRISCV64Equal
import Proofs.GSAllocRISCV64Equal

noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem alignWrite (e : Boundary c p s) {x : Address} (ok : c.writable x) : x.toNat % 8 = 0 := by
  rcases ok with (rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl)|⟨i,si,rfl⟩
  · exact frame_aligned e.stackAligned
  · exact aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)
  · exact aligned_offset _ 16 (frame_aligned e.stackAligned) (by decide)
  · exact e.inputAligned
  · exact aligned_offset _ 8 e.inputAligned (by decide)
  · exact aligned_offset _ 16 e.inputAligned (by decide)
  · exact aligned_offset _ 24 e.inputAligned (by decide)
  · exact aligned_offset _ 56 e.inputAligned (by decide)
  exact aligned_offset _ i e.stateAligned si.1

theorem alignRead (e : Boundary c p s) {x : Address} (ok : c.readable x 8) : x.toNat % 8 = 0 := by
  rcases ok.2 with w|rfl|rfl|rfl|rfl
  · exact alignWrite e w
  · exact aligned_offset _ 40 e.inputAligned (by decide)
  · exact aligned_offset _ 48 e.inputAligned (by decide)
  · exact aligned_offset _ 64 e.inputAligned (by decide)
  · exact aligned_offset _ 72 e.inputAligned (by decide)

theorem heapByte (e : Boundary c p s) {x : Nat} (h : GSAlloc.Slot c.q.heap x)
    {j : Nat} (hj : j < 8) : c.heap.Contains (address (c.state+word x) j) := by
  change c.heap.Contains (address (address c.state x) j)
  unfold address word GSRpc.word GSAlloc.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show x+j < c.q.heap.extent by have := h.2; omega)


open SeenFind (AtByte)

theorem argPart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ 80) {x : Address}
    (ha : AtByte (c.input+word i) 8 x) : c.arg.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  change c.arg.Contains (address (address c.input i) j)
  unfold address word GSRpc.word GSAlloc.word
  rw [address_offset]
  exact region_contains_offset _ e.argValid _ (show i+j < 80 by omega)

theorem framePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ 32) {x : Address}
    (ha : AtByte (c.frame+word i) 8 x) : c.localMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  change c.localMem.Contains (address (address c.frame i) j)
  unfold address word GSRpc.word GSAlloc.word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show i+j < 32 by omega)

theorem headPart (e : Boundary c p s) {x : Address} (ha : AtByte c.input 8 x) : c.arg.Contains x :=
  argPart e (i:=0) (by decide) (by simpa [word,GSRpc.word,GSAlloc.word] using ha)

theorem heapPart (e : Boundary c p s) {i : Nat} (si : GSAlloc.Slot c.q.heap i)
    {x : Address} (ha : AtByte (c.state+word i) 8 x) : c.heap.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  exact heapByte e si hj

theorem payloadPart (e : Boundary c p s) (nz : place c.q ≠ 0)
    {x : Address} (ha : c.payload x) : c.heap.Contains x := by
  obtain ⟨i,hi,rfl⟩ := ha
  have h := span e.valid nz
  have g := region_contains_offset _ e.heapValid ((place c.q).toNat + i)
    (show (place c.q).toNat + i < c.q.heap.extent by omega)
  simpa [Call.heap,address,Call.origin,GSSendSub.address,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using g

end Libp2p.GSSendSub.RISCV64
