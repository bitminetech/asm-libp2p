import Proofs.CtlPruneARM64Removal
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

theorem removeCall (e : Boundary c s) (h : Removing c s t pos i)
    (found : CtlPrune.target c.a.q = some i) (active : joined (c.a.q.row i)) :
    ∃ u es, LeaveRun c i t u es ∧ Waiting c s u pos i := by
  have hi := targetBound _ found
  have data := h.fresh.records i hi
  have entry := e.removeEnvironment i found t h.frame h.pc h.live h.stack h.link
    h.cell h.topic h.clock h.scoring ⟨active,e.geometry.consistent i hi active⟩ data
  obtain ⟨u,run,abi,_,post,_,foot⟩ := MeshRemove.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (removeBytes h found active hy))
  have saved : Slots c s u.mem pos (fields c.a.q) (c.a.cell i) := by
    apply h.saved.keep
    intro x k y hy
    have eq := outside y (shield e k hy)
    simp only [Memory.read8,eq]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e h found active post
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 _ _)).2.1 x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [post]
      rw [(MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 t (c.a.q.row i).mesh)).2.2.1 x n]
      exact h.frame.write _ _ ok
  obtain ⟨pc,sp,status,env,reg,vec⟩ := abi
  have ctrl : retained u = retained t := by unfold retained;rw [env]
  have keep : kept s u :=
    ⟨ctrl.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),
      fun j a b => (vec j a b).trans (h.keep.2.2 j a b)⟩
  exact ⟨u,_,⟨entry,run,rfl,h.stack,h.link,h.cell,h.topic,h.clock,h.scoring⟩,
    ⟨⟨⟨status.trans h.live,frame,keep,saved⟩,pc.trans h.link,sp.trans h.stack⟩,staged⟩⟩

end Libp2p.CtlPrune.ARM64
