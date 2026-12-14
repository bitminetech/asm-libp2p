import Proofs.KeepOutboundARM64Scalar

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
open VarintLength.ARM64 (ambient)

def stable (s : State) : State :=
  { ambient s with sp := 0, status := .Running }

theorem stableInst (base : Address) (s : State) {inst : Instr} (ok : scalar inst = true) :
    stable ((program base).evalInst inst s) = stable s := by
  unfold scalar at ok
  split at ok <;> try contradiction
  all_goals try rfl
  all_goals simp only [Program.evalInst,execInstWithSvc,execStp,execLdp,execLdr,execStr]
  all_goals repeat' first | rfl | split
  · rename_i op rd rn rm amount
    cases op <;> rfl
  · rename_i op rd rn imm
    cases op <;> rfl

theorem Retires.stable {base : Address} {s t : State} {tr : List Access} (run : Retires base tr s t) :
    ARM64.stable t = ARM64.stable s := by
  induction run with
  | done => rfl
  | step _ _ site _ _ ih => exact ih.trans (stableInst _ _ site.scalarInst)

theorem Retires.ambientEq {base : Address} {s t : State} {tr : List Access} (run : Retires base tr s t)
    (sp : t.sp = s.sp) (status : t.status = s.status) : ambient t = ambient s := by
  let rebuild (u : State) := {u with sp := s.sp, status := s.status}
  have eq := congrArg rebuild run.stable
  have left : rebuild (ARM64.stable t) = ambient t := by
    simp only [rebuild,ARM64.stable,ambient,← sp,← status]
  exact left.symm.trans eq

end Libp2p.KeepOutbound.ARM64
