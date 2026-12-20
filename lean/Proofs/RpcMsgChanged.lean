import Proofs.RpcMsgScoreData

namespace Libp2p.RpcMsg
open Arm64
variable {a : Args} {m t : Memory}

theorem headerSize (g : Geometry a) : 24 ≤ a.q.capacity := by
  have h : 24 ≤ a.q.first := g.list.header
  have k : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  omega

theorem Untouched.store (h : Untouched a m t) (x v : Word) :
    Untouched a (m.write64 x v) (t.write64 x v) := by
  have byte {u w : Memory} (same : Untouched a u w) (p : Word) (b : Byte) :
      Untouched a (u.write8 p b) (w.write8 p b) := by
    intro y hy
    by_cases eq : y = p
    · simp [Memory.read8,Memory.write8,eq]
    · simpa [Memory.read8,Memory.write8,eq] using same y hy
  unfold Memory.write64
  repeat apply byte
  exact h



theorem Untouched.score (same : Untouched a m t) (profile : BehaviourPenalty.Profile)
    (i : Nat) :
    Untouched a (ScoreInvalid.reference profile Memory.write64 a.state (RpcMsg.score a.q i) m)
      (ScoreInvalid.reference profile Memory.write64 a.state (RpcMsg.score a.q i) t) := by
  unfold ScoreInvalid.reference
  split
  · exact same.store _ _
  · exact same

end Libp2p.RpcMsg
