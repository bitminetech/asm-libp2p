import Proofs.RpcMsgRISCV64Note
import Proofs.RpcMsgRISCV64Action
import Proofs.RpcMsgRISCV64Reject
import Proofs.RpcMsgRISCV64Decision
import Proofs.RpcMsgRISCV64Choice
import Proofs.RpcMsgRISCV64Lookup
import Proofs.RpcMsgRISCV64Start
import Proofs.RpcMsgRISCV64Decode
import Proofs.RpcMsgRISCV64Restore
import Requirements.RpcMsgRISCV64Execution
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeReturn (e : Boundary c p s) (h : At c p s t (c.base+992))
    (zero : status c.a.q = 0) (effect : Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p t)) :
    ∃ xs u, Path c p es t (ignorePath c) xs u ∧ Good c p s u := by
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e h
  refine ⟨_,u,.next (t:=u) ru (.done u),⟨?_,?_⟩,abi,frame⟩
  · rw [zero]; exact ret
  · change Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p u)
    rw [mu];exact effect

theorem completeIgnore (e : Boundary c p s) (sel : selected c.a.q = none)
    (h : At c p s t (c.base+992)) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ xs u, Path c p es t (ignorePath c) xs u ∧ Good c p s u := by
  apply completeReturn e h
  · rw [status,sel]
  · rw [reference,sel];exact safe


end Libp2p.RpcMsg.RISCV64
