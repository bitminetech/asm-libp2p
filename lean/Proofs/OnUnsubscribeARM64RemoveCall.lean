import Proofs.MeshRemoveARM64Equal
import Proofs.OnUnsubscribeARM64Shield
import Proofs.OnUnsubscribeARM64Removing

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem removeCall (e : Boundary c s) (env : Environment c s)
    (h : Removing c s t i j) (yes : active c.a.q i)
    (fit : j < c.a.q.peers) (member : joined (c.a.q.row j)) :
    ∃ u es, LeaveRun c i j t u es ∧ RemoveDone c s u i j := by
  have row := e.geometry.rows i yes j fit member
  have data : MeshRemove.Inputs t.mem.read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave :=
    env.leaveFields i yes j fit member _ h.prior h.rack.time
  obtain ⟨entry,inside⟩ := env.remove i yes j fit member t h.frame h.live
    h.site h.prior ⟨member,row.mesh⟩ data
  obtain ⟨u,run,abi,_,post,_,foot⟩ := MeshRemove.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : beforeRow c s i (j+1) (project c.a u.mem) := by
    rw [nextRow,if_pos member]
    refine ⟨t,h.prior,h.site,data,?_⟩
    rw [post]
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (MeshRemove.ARM64.full (MeshRemove.ARM64.phase3 _ _)).2.1 x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write _ _ ok
  obtain ⟨pc,sp,status,env,reg,vec⟩ := abi
  have ctrl : retained u = retained t := by unfold retained;rw [env]
  have keep : kept s u :=
    ⟨ctrl.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),
      fun j a b => (vec j a b).trans (h.keep.2.2 j a b)⟩
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans h.site.link,sp.trans h.site.stack⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.ARM64
