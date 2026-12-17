import Proofs.ConnNewX86_64Reads
import Proofs.OnAcceptedAllocated
import Proofs.ConnNewX86_64Start
namespace Libp2p.OnAccepted.X86_64
open Libp2p.ConnNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : ConnNew.Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem view (e : Boundary r b s q) (tcp : q.flags = 0) :
    View read (ptr s) (out s) q (result b s q) (read s.mem ((ptr s)+1296)) := by
  apply readAllocation write read (reserve b s q) (buffer b s q) (ptr s) (out s)
    q (prepared s q) _ tcp (checkedValue b s q) (fun _ => stored _ _ _) (heapSlot e)
    (heapHeader e) (heapFixed e 1296 (by decide))
  intro nz m a d w ha hd
  obtain ⟨i,rfl,hi,lo,split⟩ := locate e.valid nz hd
  have bound := ConnNew.range e.valid (ConnNew.inside nz)
  have fit : (ConnNew.slot q).toNat+8 ≤ q.heap.extent := by unfold HeapAlloc.Request.extent; omega

  apply skipWrite
  intro x g j
  rcases ha with rfl|rfl|rfl
  · exact e.buffers _ (sub i hi.2 j) g
  · rw [show (ptr s)+ConnNew.slot q = (ptr s)+word (ConnNew.slot q).toNat by simp [word]] at g
    rcases split with h|h
    · exact apart e.valid h fit _ _ j g
    · exact apart e.valid h hi.2 _ _ g j
  · exact apart e.valid (i:=1296) lo hi.2 _ _ g j

end Libp2p.OnAccepted.X86_64
