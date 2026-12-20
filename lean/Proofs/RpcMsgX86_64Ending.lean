import Proofs.RpcMsgX86_64Note
import Proofs.RpcMsgX86_64Action
import Proofs.RpcMsgX86_64Reject
import Proofs.RpcMsgX86_64Decision
import Proofs.RpcMsgX86_64Choice
import Proofs.RpcMsgX86_64Lookup
import Proofs.RpcMsgX86_64Start
import Proofs.RpcMsgX86_64Decode
import Proofs.RpcMsgX86_64Restore
import Requirements.RpcMsgX86_64Execution

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeReturn (e : Boundary rights c s) (h : At c s t (c.base+1211))
    (zero : status c.a.q = 0) (effect : Untouched c.a (reference .x86_64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view s.mem)) (view t.mem)) :
    ∃ xs u, Path rights c es t (ignorePath c) xs u ∧ Good c s u := by
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e h
  refine ⟨_,u,.next (t:=u) ru (.done u),⟨?_,?_⟩,abi,frame⟩
  · rw [zero]; exact ret
  · change Untouched c.a (reference .x86_64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view s.mem)) (view u.mem)
    rw [mu];exact effect

theorem completeIgnore (e : Boundary rights c s) (sel : selected c.a.q = none)
    (h : At c s t (c.base+1211)) (safe : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ xs u, Path rights c es t (ignorePath c) xs u ∧ Good c s u := by
  apply completeReturn e h
  · rw [status,sel]
  · rw [reference,sel];exact safe


end Libp2p.RpcMsg.X86_64
