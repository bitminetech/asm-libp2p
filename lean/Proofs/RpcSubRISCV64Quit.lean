import Proofs.RpcSubRISCV64Retire
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem checkMesh (e : Boundary c p s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c p s t (c.base+760)) (data : Payload c.a c.frame (view p t) f i)
    (ready : Ready c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (meshEvents c i) u ∧ (view p u) = (view p t) ∧
      if offMesh c.a.q i then At c p s u (c.base+840) else At c p s u (c.base+776) ∧
        u.regs.get? .x10 = some (c.a.sub i) := by
  have row := e.geometry.layout hi
  have old := row.memberAt (Ready.node e.geometry ready) (initialData e) hi
  obtain ⟨a,ra,ha,ma,a0,a6⟩ := meshBit e h data.cell row.editCell.read old
  by_cases off : offMesh c.a.q i
  · obtain ⟨u,ru,hu,mu⟩ := offMeshYes e ha a6 off
    exact ⟨u,ra.append ru,mu.trans ma,by rw [if_pos off];exact hu⟩
  obtain ⟨u,ru,hu,mu,u0⟩ := offMeshNo e ha a6 off
  exact ⟨u,ra.append ru,mu.trans ma,by rw [if_neg off];exact ⟨hu,u0.trans a0⟩⟩

theorem detachMesh (e : Boundary c p s) (env : RemoveEnvironment c p s)
    (i : Nat) (hi : i < c.a.q.entries.length) (onMesh : ¬offMesh c.a.q i)
    (h : At c p s t (c.base+776)) (cell : t.regs.get? .x10 = some (c.a.sub i))
    (data : Payload c.a c.frame (view p t) f i) (lim : (topic c.a.q f).length ≤ 256)
    (ready : Ready c.a (view p s) (view p t)) :
    ∃ a u xs, Segment c.base c.caller t (removeEvents c) a ∧ LeaveRun c p i a u xs ∧
      At c p s u (c.base+840) ∧ Payload c.a c.frame (view p u) f i ∧
      Untouched c.a (leftMesh .riscv64 c.a i (view p t)) (view p u) := by
  obtain ⟨v,rv,hv,mv,v0,v1,v2,v3⟩ := removeArgs e h cell data.row
  obtain ⟨a,ra,ha,site,ua,ba⟩ := toRemove e hv v0 v1 v2 v3
  rw [mv] at ua ba
  have safe : Ready c.a (view p s) (view p a) :=
    fun x hx away => (ua x hx).trans (ready x hx away)
  have valid : MeshRemove.valid (c.a.q.membership i) := ⟨onMesh,e.geometry.mesh _ hi onMesh⟩
  obtain ⟨u,xs,ru,hu,su,bu⟩ := removeCall e env i hi valid ha site
    (Ready.fields e.geometry hi safe (initialData e))
  refine ⟨a,u,xs,rv.append ra,ru,hu,data.keep lim (stay e ?_ 48 424 (by decide)),?_⟩
  · exact fun x hx => (bu x hx).trans (ba x hx)
  · rw [leftMesh,if_neg onMesh]
    exact (ua.meshUpdate _ _ _ _).trans su

theorem retire (e : Boundary c p s) (i : Nat) (hi : i < c.a.q.entries.length)
    (h : At c p s t (c.base+840)) (data : Payload c.a c.frame (view p t) f i)
    (ready : Ready c.a (view p s) m)
    (effect : Untouched c.a (leftMesh .riscv64 c.a i m) (view p t)) :
    ∃ u, Segment c.base c.caller t (tidyEvents c i) u ∧ At c p s u (c.base+924) ∧
      Untouched c.a (leave .riscv64 Arm64.Memory.write64 (c.a.sub i) (c.a.topic i) c.a.q i m) (view p u) := by
  obtain ⟨u,ru,hu,mu⟩ := tidy e i (e.geometry.layout hi) h data
    (leaving e.geometry hi ready (initialData e) effect)
  exact ⟨u,ru,hu,by rw [mu,leaveResult];exact effect.tidy i⟩

end Libp2p.RpcSub.RISCV64
