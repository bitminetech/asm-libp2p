import Proofs.RpcMsgRISCV64Pack
import Proofs.RpcMsgRISCV64Gate
import Models.RpcMsgRISCV64GatePath
import Proofs.RpcMsgRISCV64Branch0
import Proofs.RpcMsgRISCV64Branch3
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem gate (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (gateEvents c) u ∧
      At c p s u (c.base+108) ∧ Untouched c.a (view p s) (view p u) ∧ Contents c.a.q c.frame (view p u) 0 {} := by
  have g := e.geometry
  have data := initialData e
  obtain ⟨t,rt,ht,safe,in0,in1,_,_⟩ := enter e
  have req : (c.a.input,24) ∈ c.a.buffers := by simp [Args.buffers]
  have first := Args.firstWord req (by decide)
  have tab := g.atHeader 1328 (by decide)
  obtain ⟨k,rk,hk,mk,k1,k4,k5⟩ := peerAddress e ht in0 in1
    first ((safe.wordAt first).trans data.peer) tab ((safe.wordAt tab).trans data.peers)
  have addr : word c.a.q.peers + c.a.state + word c.a.q.peer * 184#64 = c.a.peer := by
    simp only [Args.peer,word,BitVec.ofNat_add,BitVec.ofNat_mul]
    rw [BitVec.add_comm _ c.a.state,BitVec.add_assoc]
  rw [addr] at k4
  have extent := g.peers
  have region : (c.a.state,c.a.extent) ∈ c.a.buffers := by simp [Args.buffers]
  have sw : Untouched c.a (view p s) (view p k) := by rw [mk];exact safe
  have gen := Args.access (i:=c.a.q.peers+c.a.q.peer*184) region (by omega)
  have offs := Args.access (i:=8) req (by decide)
  have len := Args.access (i:=16) req (by decide)
  obtain ⟨y,ry,hy,my⟩ := rememberPeer e hk k1 k4 k5
    gen ((sw.wordAt gen).trans data.generation) offs ((sw.wordAt offs).trans data.offset)
    len ((sw.wordAt len).trans data.length)
  obtain ⟨u,ru,hu,mu⟩ := emptyFields e hy
  refine ⟨u,?_,?_⟩
  · exact ((rt.append rk).append ry).append ru
  · rw [mu,my]
    exact ⟨hu,((((((((sw.trans ((workspace e).write _ 48 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 64 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 88 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 120 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 128 (by decide) (by decide) (by decide) _)),initialContents _ _ _⟩

theorem checkName (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f)
    (h : At c p s t (c.base+296)) (data : Contents c.a.q c.frame (view p t) pos f) :
    ∃ u, Segment c.base c.caller t (checkEvents c f) u ∧ (view p u) = (view p t) ∧
      if absent f then At c p s u (c.base+992) else At c p s u (c.base+312) ∧
        u.regs.get? .x16 = some (word f.topic.size) := by
  have fit := e.geometry.fit
  have ts := b.topic.1
  obtain ⟨y,ry,hy,my,y6⟩ := getSize e h data.nameLen
  by_cases empty : f.topic.size = 0
  · obtain ⟨u,ru,hu,mu⟩ := emptyTopicYes e hy y6 (by simp [word,empty])
    refine ⟨u,?_,mu.trans my,?_⟩
    · rw [checkEvents,if_pos empty,List.append_nil]
      exact (ry.append ru)
    · rw [if_pos (show absent f from .inl empty)];exact hu
  have value : (word f.topic.size).toNat = f.topic.size := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nz : word f.topic.size ≠ 0 := fun he => empty (value.symm.trans (congrArg BitVec.toNat he))
  obtain ⟨d,rd,hd,md,d6⟩ := emptyTopicNo e hy y6 nz
  by_cases big : 256 < f.topic.size
  · obtain ⟨u,ru,hu,mu⟩ := longTopicYes e hd (d6.trans y6) (by
      change 257 ≤ (word f.topic.size).toNat;omega)
    refine ⟨u,?_,mu.trans (md.trans my),?_⟩
    · rw [checkEvents,if_neg empty]
      exact ((ry.append rd).append ru)
    · rw [if_pos (show absent f from .inr big)];exact hu
  obtain ⟨u,ru,hu,mu,u6⟩ := longTopicNo e hd (d6.trans y6) (by
    change (word f.topic.size).toNat < 257;omega)
  refine ⟨u,?_,mu.trans (md.trans my),?_⟩
  · rw [checkEvents,if_neg empty]
    exact ((ry.append rd).append ru)
  · rw [if_neg (show ¬absent f by simp [absent,empty,big])]
    exact ⟨hu,u6.trans (d6.trans y6)⟩

end Libp2p.RpcMsg.RISCV64
