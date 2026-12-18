import Proofs.OnOpenStreamX86_64PeerMemory
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64Ranges
namespace Libp2p.OnOpenStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


local instance placePeerStable : Peer.X86_64.Placement := peerPlacement

theorem lookupStable (b : Word) (s : Cpu) (q : Request) :
    Stable (lookupWrites s) (saved s) (looked b s q) := by
  let u := invoke s (b+48) (arg s+16) (frame s+88) (saved s)
  have init : Stable (lookupWrites s) (saved s) u.mem :=
    wrote (self _ _) (p:=link s) (v:=b+48) (fun _ h => .inr (.inl h))
  intro x hx
  apply Eq.trans _ (init x hx)
  apply Peer.X86_64.outside (s:=u) (g:=q.peers) (base:=b-100096) (a:=x)
  · rintro ⟨k,hk,eq⟩
    apply hx
    right; right
    refine ⟨1184+k,by omega,?_⟩
    change x = link s - 96#64 + word k at eq
    unfold word at eq
    bv_omega
  · exact fun h => hx (.inl h)

end Libp2p.OnOpenStream.X86_64
