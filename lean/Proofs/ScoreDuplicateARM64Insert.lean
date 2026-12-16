import Proofs.ScoreDuplicateARM64Writes
import Proofs.ScoreDuplicateARM64Window
namespace Libp2p.ScoreDuplicate.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem slotInState (h : Valid q) (free : q.entries.length < 12) (y : Word)
    (atSlot : Contains (slot (ptr s) q) 2 y) : Rest s q y := by
  rw [slotLocation] at atSlot
  exact .inr (subrange _ (slotFits h free).2 atSlot)

theorem headerInState (h : Valid q) (y : Word)
    (atSlot : Contains (seenAddr (ptr s) q+64) 8 y) : Rest s q y := by
  have within : q.seen + 64 + 8 ≤ q.extent := by have := h.seenExtent; omega
  unfold seenAddr word at atSlot
  apply Or.inr

  apply subrange _ within
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using atSlot

def withPeer (s : State) (q : Request) := half (saved s) (slot (ptr s) q) (BitVec.ofNat 16 q.peer)

theorem putPeer (s : State) (h : Valid q) (free : q.entries.length < 12) :
    Stable (Rest s q) (saved s) (withPeer s q) := by
  unfold withPeer half
  refine ⟨fun a => by simp only [Memory.write16,write8_perm],?_,
    fun a k => by simp only [Memory.canWrite,Memory.write16,write8_allPerm],?_⟩
  · intro a k ha
    unfold Memory.write16
    exact PeerEvict.ARM64.writeByteReadable _ _ _ (PeerEvict.ARM64.writeByteReadable _ _ _ ha)
  · intro y hy
    have h0 : y ≠ slot (ptr s) q := fun eq => hy (slotInState h free y ⟨0,by simpa using eq⟩)
    have h1 : y ≠ slot (ptr s) q + 1#64 := fun eq => hy (slotInState h free y ⟨1,eq⟩)
    simp [Memory.write16,Memory.write8,h0,h1]

theorem putHeader (s : State) (h : Valid q) (free : q.entries.length < 12) :
    Stable (Rest s q) (saved s) (appendPeer Memory.write64 half (ptr s) q (saved s)) :=
  (putPeer s h free).word (headerInState h)

end Libp2p.ScoreDuplicate.ARM64
