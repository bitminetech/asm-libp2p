import Proofs.RpcSubARM64Retire

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem checkMesh (e : Boundary c s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c s t (c.base+824)) (data : Payload c.a c.frame t.mem f i)
    (ready : Ready c.a s.mem t.mem) :
    ∃ u, Segment c.base t (meshEvents c i) u ∧ u.mem = t.mem ∧
      if offMesh c.a.q i then At c s u (c.base+864) else At c s u (c.base+844) ∧
        u.readReg64 .x0 = c.a.sub i := by
  have row := e.geometry.layout hi
  have old := row.memberAt (Ready.node e.geometry ready) (initialData e) hi
  obtain ⟨a,ra,ha,ma,a0,a6⟩ := meshBit e h data.cell row.editCell.read old
  by_cases off : offMesh c.a.q i
  · obtain ⟨u,ru,hu,mu⟩ := offMeshYes e ha a6 off
    exact ⟨u,ra.append ru,mu.trans ma,by rw [if_pos off];exact hu⟩
  obtain ⟨u,ru,hu,mu,u0⟩ := offMeshNo e ha a6 off
  exact ⟨u,ra.append ru,mu.trans ma,by rw [if_neg off];exact ⟨hu,u0.trans a0⟩⟩

theorem detachMesh (e : Boundary c s) (env : RemoveEnvironment c s)
    (i : Nat) (hi : i < c.a.q.entries.length) (onMesh : ¬offMesh c.a.q i)
    (h : At c s t (c.base+844)) (cell : t.readReg64 .x0 = c.a.sub i)
    (data : Payload c.a c.frame t.mem f i) (lim : (topic c.a.q f).length ≤ 256)
    (ready : Ready c.a s.mem t.mem) :
    ∃ a u xs, Segment c.base t (removeEvents c) a ∧ LeaveRun c i a u xs ∧
      At c s u (c.base+864) ∧ Payload c.a c.frame u.mem f i ∧
      Untouched c.a (leftMesh .arm64 c.a i t.mem) u.mem := by
  obtain ⟨v,rv,hv,mv,v0,v1,v2,v3⟩ := removeArgs e h cell data.row
  obtain ⟨a,ra,ha,site,ua,ba⟩ := toRemove e hv v0 v1 v2 v3
  rw [mv] at ua ba
  have safe : Ready c.a s.mem a.mem :=
    fun x hx away => (ua x hx).trans (ready x hx away)
  have valid : MeshRemove.valid (c.a.q.membership i) := ⟨onMesh,e.geometry.mesh _ hi onMesh⟩
  obtain ⟨u,xs,ru,hu,su,bu⟩ := removeCall e env i hi valid ha site
    (Ready.fields e.geometry hi safe (initialData e))
  refine ⟨a,u,xs,rv.append ra,ru,hu,data.keep lim (stay e ?_ 48 424 (by decide)),?_⟩
  · exact fun x hx => (bu x hx).trans (ba x hx)
  · rw [leftMesh,if_neg onMesh]
    exact (ua.meshUpdate _ _ _ _).trans su

theorem retire (e : Boundary c s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c s t (c.base+864)) (data : Payload c.a c.frame t.mem f i)
    (ready : Ready c.a s.mem m)
    (effect : Untouched c.a (leftMesh .arm64 c.a i m) t.mem) :
    ∃ u, Segment c.base t (tidyEvents c i) u ∧ At c s u (c.base+952) ∧
      Untouched c.a (leave .arm64 Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) c.a.q i m) u.mem := by
  obtain ⟨u,ru,hu,mu⟩ := tidy e i (e.geometry.layout hi) h data
    (leaving e.geometry hi ready (initialData e) effect)
  exact ⟨u,ru,hu,by rw [mu,leaveResult];exact effect.tidy i⟩

end Libp2p.RpcSub.ARM64
