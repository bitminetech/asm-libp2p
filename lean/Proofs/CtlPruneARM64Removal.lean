import Proofs.CtlPruneARM64LeaveFoot
import Models.CtlPruneARM64Leave

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem beforeRemoval (e : Boundary c s) (h : Removing c s t pos i) :
    Untouched c.a t.mem (MeshRemove.ARM64.spills t) := by
  have keep (m : Arm64.Memory) (v : Word) (j : Nat) (fit : j+8 ≤ 32) :
      Untouched c.a m (m.write64 (c.frame-32+word j) v) := by
    intro x hx
    exact Except.store _ _ _ _ (fun inc => e.stackApart _ (nestedStack (covers.slice inc fit)) hx)
  have start (m : Arm64.Memory) (v : Word) :
      Untouched c.a m (m.write64 (c.frame-32) v) := by
    simpa [word] using keep m v 0 (by decide)
  simp only [MeshRemove.ARM64.spills,frameAt h]
  exact (((start _ _).trans (keep _ _ 8 (by decide))).trans
    (keep _ _ 16 (by decide))).trans (keep _ _ 24 (by decide))

theorem afterRemoval (e : Boundary c s) (h : Removing c s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i))
    (post : u.mem = MeshRemove.ARM64.result t (c.a.q.row i).mesh) :
    Staged .arm64 c.a u.mem := by
  have done := removal e.geometry ((beforeRemoval e h).inputs e.geometry h.fresh) found active .arm64
  have cell : MeshRemove.ARM64.ptr t = c.a.cell i := h.cell
  have topic : MeshRemove.ARM64.arg t = c.a.topic i := h.topic
  rw [post,MeshRemove.ARM64.result,cell,topic]
  exact done

end Libp2p.CtlPrune.ARM64
