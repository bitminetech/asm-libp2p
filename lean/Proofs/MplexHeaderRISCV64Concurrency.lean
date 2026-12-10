import Proofs.MplexHeaderRISCV64Execution
import Proofs.VarintPutRISCV64Concurrency

namespace Libp2p.MplexHeader.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine region_contains_offset)
open Libp2p.VarintPut.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers
  view_patch_peer mappedBytes_peers patchWord_commute_peers)

abbrev Peer := Address × BitVec 8

/-- A peer write changes ordinary physical RAM outside all borrowed regions. -/
def PeerSafe (p : Placement) (base input out sp peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ r ∈ [wrapperRegion base, writerRegion base, inputRegion input,
    outputRegion out, stackRegion sp], ∀ a, r.Contains a → p.physical a ≠ peer

def SafeWrites (p : Placement) (base input out sp : Address) (writes : List Peer) : Prop :=
  ∀ w ∈ writes, PeerSafe p base input out sp w.1

theorem SafeWrites.stable {p : Placement} {s t : Machine} {base input out sp : Address}
    {writes : List Peer} (safe : SafeWrites p base input out sp writes) (stable : Stable p s t) :
    Stable p s (applyPeerWrites t writes) :=
  stable.trans (Stable.fromWriter
    (VarintPut.RISCV64.stable_peers p t writes (fun w h => (safe w h).1)))

theorem SafeWrites.span {p : Placement} {base input out sp : Address} {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) {r : Region}
    (loan : r ∈ [wrapperRegion base, writerRegion base, inputRegion input, outputRegion out, stackRegion sp])
    {a : Address} {n : Nat} (span : Span r a n) :
    ∀ w ∈ writes, ∀ i < n, p.physical (a + BitVec.ofNat 64 i) ≠ w.1 :=
  fun w h i hi => (safe w h).2 r loan _ (span i hi)

theorem SafeWrites.image {p : Placement} {base input out sp : Address} {writes : List Peer}
    (safe : SafeWrites p base input out sp writes) {s : Machine}
    (valid : (wrapperRegion base).Valid) (loaded : ImageMapped (p.view s) base) :
    ImageMapped (p.view (applyPeerWrites s writes)) base := by
  intro i hi
  have apart : ∀ w ∈ writes, p.physical (base + BitVec.ofNat 64 i) ≠ w.1 :=
    fun w h => (safe w h).2 (wrapperRegion base) (by simp) _
      (region_contains_offset (wrapperRegion base) valid i
        (show i < executableExtent from Nat.lt_trans hi (by decide)))
  have unchanged : (p.view (applyPeerWrites s writes)).byteAt (base + BitVec.ofNat 64 i) =
      (p.view s).byteAt (base + BitVec.ofNat 64 i) := by
    clear loaded safe
    induction writes generalizing s with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (VarintPut.RISCV64.patchByte s w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v h => apart v (by simp [h])),
        view_patch_peer p s w.1 (base + BitVec.ofNat 64 i) w.2 (apart w (by simp))]
  exact unchanged.trans (loaded i hi)

end Libp2p.MplexHeader.RISCV64
