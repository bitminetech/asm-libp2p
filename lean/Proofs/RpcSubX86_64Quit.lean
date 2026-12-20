import Proofs.RpcSubX86_64Retire

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem checkMesh (e : Boundary rights c s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c s t (c.base+1006)) (data : Payload c.a c.frame (view t.mem) f i)
    (ready : Ready c.a (view s.mem) (view t.mem)) :
    ∃ u, Segment rights c.base t (meshEvents c i) u ∧ (view u.mem) = (view t.mem) ∧
      if offMesh c.a.q i then At c s u (c.base+1051) else At c s u (c.base+1024) ∧
        u.regs.rdi = c.a.sub i := by
  have row := e.geometry.layout hi
  have old := row.memberAt (Ready.node e.geometry ready) (initialData e) hi
  obtain ⟨a,ra,ha,ma,a0,a6⟩ := meshBit e h data.cell row.editCell.read old
  by_cases off : offMesh c.a.q i
  · obtain ⟨u,ru,hu,mu⟩ := offMeshYes e ha a6 off
    exact ⟨u,ra.append ru,mu.trans ma,by rw [if_pos off];exact hu⟩
  obtain ⟨u,ru,hu,mu,u0⟩ := offMeshNo e ha a6 off
  exact ⟨u,ra.append ru,mu.trans ma,by rw [if_neg off];exact ⟨hu,u0.trans a0⟩⟩

theorem detachMesh (e : Boundary rights c s) (env : RemoveEnvironment rights c s)
    (i : Nat) (hi : i < c.a.q.entries.length) (onMesh : ¬offMesh c.a.q i)
    (h : At c s t (c.base+1024)) (cell : t.regs.rdi = c.a.sub i)
    (data : Payload c.a c.frame (view t.mem) f i) (lim : (topic c.a.q f).length ≤ 256)
    (ready : Ready c.a (view s.mem) (view t.mem)) :
    ∃ a u xs, Segment rights c.base t (removeEvents c) a ∧ LeaveRun rights c i a u xs ∧
      At c s u (c.base+1051) ∧ Payload c.a c.frame (view u.mem) f i ∧
      Untouched c.a (leftMesh .x86_64 c.a i (view t.mem)) (view u.mem) := by
  obtain ⟨v,rv,hv,mv,v0,v1,v2,v3⟩ := removeArgs e h cell data.row
  obtain ⟨a,ra,ha,site,ua,ba⟩ := toRemove e hv v0 v1 v2 v3
  rw [mv] at ua ba
  have safe : Ready c.a (view s.mem) (view a.mem) :=
    fun x hx away => (ua x hx).trans (ready x hx away)
  have valid : MeshRemove.valid (c.a.q.membership i) := ⟨onMesh,e.geometry.mesh _ hi onMesh⟩
  obtain ⟨u,xs,ru,hu,su,bu⟩ := removeCall e env i hi valid ha site
    (Ready.fields e.geometry hi safe (initialData e))
  refine ⟨a,u,xs,rv.append ra,ru,hu,data.keep lim (stay e ?_ 48 424 (by decide)),?_⟩
  · exact fun x hx => (bu x hx).trans (ba x hx)
  · rw [leftMesh,if_neg onMesh]
    exact (ua.meshUpdate _ _ _ _).trans su

theorem retire (e : Boundary rights c s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c s t (c.base+1051)) (data : Payload c.a c.frame (view t.mem) f i)
    (ready : Ready c.a (view s.mem) m)
    (effect : Untouched c.a (leftMesh .x86_64 c.a i m) (view t.mem)) :
    ∃ u, Segment rights c.base t (tidyEvents c i) u ∧ At c s u (c.base+1146) ∧
      Untouched c.a (leave .x86_64 Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) c.a.q i m) (view u.mem) := by
  obtain ⟨u,ru,hu,mu⟩ := tidy e i (e.geometry.layout hi) h data
    (leaving e.geometry hi ready (initialData e) effect)
  exact ⟨u,ru,hu,by rw [mu,leaveResult];exact effect.tidy i⟩

end Libp2p.RpcSub.X86_64
