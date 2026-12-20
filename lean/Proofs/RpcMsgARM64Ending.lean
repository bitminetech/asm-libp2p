import Proofs.RpcMsgARM64Note
import Proofs.RpcMsgARM64Action
import Proofs.RpcMsgARM64Reject
import Proofs.RpcMsgARM64Decision
import Proofs.RpcMsgARM64Choice
import Proofs.RpcMsgARM64Lookup
import Proofs.RpcMsgARM64Start
import Proofs.RpcMsgARM64Decode
import Proofs.RpcMsgARM64Restore
import Requirements.RpcMsgARM64Execution

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeReturn (e : Boundary c s) (h : At c s t (c.base+996))
    (zero : status c.a.q = 0) (effect : Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) t.mem) :
    ∃ xs u, Path c es t (ignorePath c) xs u ∧ Good c s u := by
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e h
  refine ⟨_,u,.next (t:=u) ru (.done u),⟨?_,?_⟩,abi,frame⟩
  · rw [zero]; exact ret
  · change Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) u.mem
    rw [mu];exact effect

theorem completeIgnore (e : Boundary c s) (sel : selected c.a.q = none)
    (h : At c s t (c.base+996)) (safe : Untouched c.a s.mem t.mem) :
    ∃ xs u, Path c es t (ignorePath c) xs u ∧ Good c s u := by
  apply completeReturn e h
  · rw [status,sel]
  · rw [reference,sel];exact safe


end Libp2p.RpcMsg.ARM64
