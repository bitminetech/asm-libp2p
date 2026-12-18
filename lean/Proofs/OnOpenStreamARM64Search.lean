import Proofs.OnOpenStreamARM64Start
import Proofs.OnOpenStreamARM64PathCheck
import Proofs.OnOpenStreamARM64PathInspect
import Proofs.OnOpenStreamARM64PeerAgreement
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

local instance searchPlace : Peer.ARM64.Placement := peerPlacement

theorem search (e : CallBoundary b s q) :
    ∃ u w t, Part b s q savePath s u ∧ Piece b s q u w .lookup ∧
      Part b s q checkPath w t ∧
      Live s t (if peer q = 0 then (b+272) else (b+48)) ∧
      t.mem = looked b s q ∧ t.readReg64 .x4 = peer q := by
  obtain ⟨u,part,held,memory,p0,p1,p2,lr⟩ := start e
  have args : lookupArgs b s u := ⟨⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,memory⟩,p2⟩
  have en := e.lookupEntry u args
  let v := invoke s (b+40) (arg s+16) (frame s+72) (saved s)
  let w := Peer.ARM64.finalState (b-96016) u q.peers
  obtain ⟨run,mem,pc,sp,_,fp,_⟩ := Peer.ARM64.serial en
  have env := (Peer.ARM64.effectsExact en).2
  have live : Live s w (b+40) := by
    refine ⟨pc.trans lr,(congrArg State.status env).trans held.running,sp.trans held.sp,
      fp.trans held.fp,env.trans held.env,?_⟩
    intro j hj ha hb hc
    exact (Peer.ARM64.abiExact en j (by omega)).trans (held.regs j hj ha hb hc)
  have result : w.mem = looked b s q :=
    mem.trans (peerAgreement u v q.peers memory held.sp p0 p1 p2 held.fp lr)
  obtain ⟨t,part2,d,m,h⟩ := stepCheck e live result (lookedSafe b s q) (lookupRead e)
  exact ⟨u,w,t,part,⟨args,en,run⟩,part2,d,m,h⟩

end Libp2p.OnOpenStream.ARM64
