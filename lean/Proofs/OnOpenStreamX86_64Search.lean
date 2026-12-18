import Proofs.OnOpenStreamX86_64Start
import Proofs.OnOpenStreamX86_64PathCheck
import Proofs.OnOpenStreamX86_64PathInspect
import Proofs.HeapAllocX86_64Memory
import Proofs.OnOpenStreamX86_64PeerAgreement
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

local instance searchPlace : Peer.X86_64.Placement := peerPlacement

theorem search (e : Boundary r b s q) :
    ∃ u w t, Part r b s q savePath s u ∧ Piece r b s q u w .lookup ∧
      Part r b s q checkPath w t ∧
      Live s t (if peer q = 0 then (b+350) else (b+62)) ∧
      t.mem = looked b s q ∧ t.regs.r8 = peer q := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1,p2⟩ := start e
  have back : ret u = (b+48) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : lookupArgs b s u := ⟨⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩,p2⟩
  have en := e.lookupEntry u args
  let v := invoke s (b+48) (arg s+16) (frame s+88) (saved s)
  let w := Peer.X86_64.finalState u q.peers
  obtain ⟨run,site,top,status,_,mem⟩ := Peer.X86_64.serial en
  have live : Live s w (b+48) := by
    refine ⟨site.trans back,status,top.trans ?_,keepChain held ?_⟩
    · rw [sp]; unfold link; bv_omega
    obtain ⟨_,env,kept⟩ := Peer.X86_64.callable_kept en
    simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at env
    exact ⟨kept .rbx (by simp [Peer.X86_64.Preserved]),kept .rbp (by simp [Peer.X86_64.Preserved]),kept .r12 (by simp [Peer.X86_64.Preserved]),kept .r13 (by simp [Peer.X86_64.Preserved]),kept .r14 (by simp [Peer.X86_64.Preserved]),kept .r15 (by simp [Peer.X86_64.Preserved]),env⟩
  have result : w.mem = looked b s q :=
    mem.trans (peerAgreement (b-100096) u v q.peers memory sp p0 p1 p2)
  obtain ⟨t,part2,d,m,h⟩ := stepCheck e live result (lookedSafe b s q) (lookupRead e)
  exact ⟨u,w,t,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.OnOpenStream.X86_64
