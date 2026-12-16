import Proofs.ScoreDuplicateX86_64Writes
import Proofs.ScoreDuplicateX86_64Window
namespace Libp2p.ScoreDuplicate.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem slotInState (h : Valid q) (free : q.entries.length < 12) (y : Word)
    (atSlot : Region (slot (ptr s) q) 2 y) : Rest s q y := by
  rw [slotLocation] at atSlot
  exact .inr (.inr (sub _ (slotFits h free).2 atSlot))

theorem headerInState (h : Valid q) (y : Word)
    (atSlot : Region (seenAddr (ptr s) q+64) 8 y) : Rest s q y := by
  have within : q.seen + 64 + 8 ≤ q.extent := by have := h.seenExtent; omega
  unfold seenAddr word at atSlot
  apply Or.inr
  apply Or.inr
  apply sub _ within
  simpa only [word,BitVec.ofNat_add,BitVec.add_assoc] using atSlot

def withPeer (s : Cpu) (q : Request) := half (saved s) (slot (ptr s) q) (BitVec.ofNat 16 q.peer)

theorem putPeer (s : Cpu) (h : Valid q) (free : q.entries.length < 12) :
    Stable (Rest s q) (saved s) (withPeer s q) := by
  intro y hy
  change ((saved s).writeN (slot (ptr s) q) ((BitVec.ofNat 16 q.peer).setWidth 64) 2).read y = (saved s).read y
  exact VarintLength.X86_64.writeN_outside (saved s) (slot (ptr s) q) y ((BitVec.ofNat 16 q.peer).setWidth 64) 2
    (fun j hj he => hy (slotInState h free y ⟨j,hj,he⟩))

theorem putHeader (s : Cpu) (h : Valid q) (free : q.entries.length < 12) :
    Stable (Rest s q) (saved s) (appendPeer write half (ptr s) q (saved s)) :=
  wrote (putPeer s h free) (headerInState h)

end Libp2p.ScoreDuplicate.X86_64
