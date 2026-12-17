import Proofs.ConnNewARM64Reads
import Proofs.OnAcceptedAllocated
import Proofs.ConnNewARM64Select
namespace Libp2p.OnAccepted.ARM64
open Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : ConnNew.Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem view (e : CallBoundary b s q) (tcp : q.flags = 0) :
    View Memory.read64 (ptr s) (out s) q (result s q) (Memory.read64 s.mem ((ptr s)+1296)) := by
  apply readAllocation Memory.write64 Memory.read64 (reserve s q) (buffer s q) (ptr s) (out s)
    q (prepared s q) _ tcp (checkedValue s q) (fun _ => readWordWrite _ _ _) (heapSlot e)
    (heapHeader e) (heapFixed e 1296 (by decide))
  intro nz m a d w ha hd
  obtain ⟨i,rfl,hi,lo,split⟩ := locate e.valid nz hd
  have bound := ConnNew.range e.valid (ConnNew.inside nz)
  have fit : (ConnNew.slot q).toNat+8 ≤ q.heap.extent := by unfold HeapAlloc.Request.extent; omega

  apply skipWrite
  intro x g j
  rcases ha with rfl|rfl|rfl
  · exact e.buffers _ (subrange i hi.2 j) g
  · rw [show (ptr s)+ConnNew.slot q = (ptr s)+word (ConnNew.slot q).toNat by simp [word]] at g
    rcases split with h|h
    · exact apart e.valid h fit _ _ j g
    · exact apart e.valid h hi.2 _ _ g j
  · exact apart e.valid (i:=1296) lo hi.2 _ _ g j

end Libp2p.OnAccepted.ARM64
