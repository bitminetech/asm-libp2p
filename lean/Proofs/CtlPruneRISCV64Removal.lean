import Proofs.CtlPruneRISCV64LeaveFoot
import Models.CtlPruneRISCV64Leave
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}


theorem afterRemoval (e : Boundary c p s) (h : Removing c p s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i))
    (post : MeshRemove.RISCV64.Value (c.leave i) p t u) :
    Staged .riscv64 c.a (view p u) := by
  have moved : view p (MeshRemove.RISCV64.result (c.leave i) p t) =
      MeshRemove.update .riscv64 (c.a.q.row i).mesh Arm64.Memory.write64 (c.a.cell i)
        (c.a.topic i) (view p t) := by
    simp only [MeshRemove.RISCV64.result,Call.leave,MeshRemove.update,ScoreMeshLeave.applyUpdate,
      show MeshRemove.RISCV64.storeWord p = storeWord p from rfl]
    split <;> simp only [writeView e]
  have complete := removal e.geometry h.fresh found active .riscv64
  rw [← moved] at complete
  apply complete.keep e.geometry
  intro x hx
  apply asByte e
  apply post.1
  intro y hy eq
  rw [e.flat] at eq
  subst y
  exact e.stackApart _ (nestedStack (privateStack hy)) hx

end Libp2p.CtlPrune.RISCV64
