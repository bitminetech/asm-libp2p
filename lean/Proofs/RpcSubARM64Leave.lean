import Proofs.RpcSubARM64Removal

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem removeCall (e : Boundary c s) (env : RemoveEnvironment c s)
    (i : Nat) (hi : i < c.a.q.entries.length) (valid : MeshRemove.valid (c.a.q.membership i))
    (h : Held c s t) (site : RemoveSite c (c.a.sub i) (c.a.topic i) t)
    (data : MeshRemove.Inputs t.mem.read64 (c.a.sub i) (c.a.topic i) c.a.now (c.a.state+920)
      (c.a.q.membership i)) :
    ∃ u es, LeaveRun c i t u es ∧ At c s u (c.base+864) ∧
      Untouched c.a (MeshRemove.update .arm64 (c.a.q.membership i) Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) t.mem) u.mem ∧ Beyond c t.mem u.mem := by
  have entry := env i hi valid t h.frame h.live site data
  have r := e.geometry.layout hi
  obtain ⟨u,run,abi,_,post,_,foot⟩ := MeshRemove.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (removeBytes site r hy))
  have beyond : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have saved := Slots.keep e h.saved beyond
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have staged := afterRemoval e site post
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 _ _)).2.1 x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [post]
      rw [(MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 t (c.a.q.membership i))).2.2.1 x n]
      exact h.frame.write _ _ ok
  obtain ⟨pc,sp,status,env,reg,vec⟩ := abi
  have ctrl : retained u = retained t := by unfold retained;rw [env]
  have keep : kept s u :=
    ⟨ctrl.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),
      fun j a b => (vec j a b).trans (h.keep.2.2 j a b)⟩

  exact ⟨u,_,⟨entry,run,rfl,site⟩,⟨⟨status.trans h.live,frame,keep,saved⟩,
    pc.trans site.link,sp.trans site.stack⟩,staged,beyond⟩

end Libp2p.RpcSub.ARM64
