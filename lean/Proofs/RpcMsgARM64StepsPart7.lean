import Proofs.RpcMsgARM64Scalar
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

private theorem evalAt252 (base : Word) (s : State)
    (_pc : s.pc = address base (4 * 252)) (_grant : allowed s 252) :
    (program base).evalInst (instructions[252]'(by decide)) s = scalar base s 252 := by
  have op : instructions[252]'(by decide) = .ret .lr := rfl
  rw [op]
  check_rpc_msg_scalar _pc _grant s

theorem evalScalar7 (base : Word) (s : State) (i : Fin 253)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) (range : 252 ≤ i.val ∧ i.val < 253) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 253 at hi
  change 252 ≤ i ∧ i < 253 at range
  have idx : i = 252 := by omega
  rcases idx with rfl
  · exact evalAt252 base s pc grant

end Libp2p.RpcMsg.ARM64
