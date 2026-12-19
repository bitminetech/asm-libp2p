import Proofs.CtlPruneX86_64LeaveFoot
import Models.CtlPruneX86_64Leave

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem beforeRemoval (e : Boundary rights c s) (h : Removing c s t pos i) :
    Untouched c.a (view t.mem) (view (MeshRemove.X86_64.spills c.remove t)) := by
  have keep (m : Arm64.Memory) (v : Word) (j : Nat) (fit : j+8 ≤ 40) :
      Untouched c.a m (m.write64 (c.frame-40+word j) v) := by
    intro x hx
    exact Except.store _ _ _ _ (fun inc => e.stackApart _ (nestedStack (covers.slice inc fit)) hx)
  have start (m : Arm64.Memory) (v : Word) :
      Untouched c.a m (m.write64 (c.frame-40) v) := by
    simpa [word] using keep m v 0 (by decide)
  simp only [MeshRemove.X86_64.spills,frameAt h,show MeshRemove.X86_64.write = poke from rfl,writeView]
  exact ((keep _ _ 8 (by decide)).trans (keep _ _ 16 (by decide))).trans (start _ _)

theorem afterRemoval (e : Boundary rights c s) (h : Removing c s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i))
    (post : u.mem = MeshRemove.X86_64.result c.remove t (c.a.q.row i).mesh) :
    Staged .x86_64 c.a (view u.mem) := by
  have done := removal e.geometry ((beforeRemoval e h).inputs e.geometry h.fresh) found active .x86_64
  have cell : MeshRemove.X86_64.ptr t = c.a.cell i := h.cell
  have topic : MeshRemove.X86_64.arg t = c.a.topic i := h.topic
  rw [post,MeshRemove.X86_64.result,cell,topic]
  suffices eq : view (MeshRemove.update .x86_64 (c.a.q.row i).mesh MeshRemove.X86_64.write
      (c.a.cell i) (c.a.topic i) (MeshRemove.X86_64.spills c.remove t)) =
      MeshRemove.update .x86_64 (c.a.q.row i).mesh Arm64.Memory.write64
      (c.a.cell i) (c.a.topic i) (view (MeshRemove.X86_64.spills c.remove t)) by rw [eq]; exact done
  simp only [MeshRemove.update,ScoreMeshLeave.applyUpdate,show MeshRemove.X86_64.write = poke from rfl]
  split <;> simp only [writeView]

end Libp2p.CtlPrune.X86_64
