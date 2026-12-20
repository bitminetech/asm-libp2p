import Proofs.RpcMsgRISCV64Invoke1
import Models.RpcMsgRISCV64Invalid
import Proofs.ScoreInvalidRISCV64Equal
import Proofs.RpcMsgScoreData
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


theorem resumeScore (e : Boundary c p s) (i : Nat) (hi : i < c.a.q.entries.length)
    (abi : ScoreInvalid.RISCV64.ABI (c.penalty i) t u)
    (post : ScoreInvalid.RISCV64.Value (c.penalty i) p t u)
    (foot : ScoreInvalid.RISCV64.Footprint (c.penalty i) p t u) : Stable p t u := by
  have z := abi.1
  refine ⟨?_,z.tags,z.effects,z.cycles,z.choices,?_,?_⟩
  · intro j hj fc ms
    apply z.registers
    cases j <;> first | rfl | contradiction
  · intro x no
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst x
    exact no (e.data y (Args.writesData (scoreCell e.geometry hi _ hy.2)))
  · have ctl := post.2.2
    split at ctl
    · obtain ⟨fc,ms,a,b,d,g⟩ := ctl.1.floating
      rw [a,b,d,g]
      exact .flags (.same _ _) _
    · rw [ctl.1,ctl.2]
      exact .same _ _

end Libp2p.RpcMsg.RISCV64
