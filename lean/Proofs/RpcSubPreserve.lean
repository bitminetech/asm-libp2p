import Proofs.RpcSubDeparture
import Proofs.RpcSubAppend

namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 4000000
variable {a : Args} {m t : Memory}

theorem Untouched.joining (h : Untouched a m t) (i : Nat) (f : Fields) :
    Untouched a (join Memory.write64 Memory.write8 (a.sub i) (a.topic i) a.q f i m)
      (join Memory.write64 Memory.write8 (a.sub i) (a.topic i) a.q f i t) := by
  by_cases miss : index a.q f = -1 <;> simp only [join,miss,↓reduceIte]
  · exact ((h.installing (a.topic i) f).store _ _).store _ _
  · exact (h.store _ _).store _ _

theorem Untouched.leaving (h : Untouched a m t) (p : MeshRemove.Profile) (i : Nat) :
    Untouched a (leave p Memory.write64 (a.sub i) (a.topic i) a.q i m)
      (leave p Memory.write64 (a.sub i) (a.topic i) a.q i t) := by
  rw [leaveResult,leaveResult]
  apply Untouched.tidy
  unfold leftMesh
  split
  · exact h
  · exact h.meshUpdate _ _ _ _

end Libp2p.RpcSub
