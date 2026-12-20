import Proofs.RpcMsgX86_64Pack
import Proofs.RpcMsgX86_64Gate
import Models.RpcMsgX86_64GatePath
import Proofs.RpcMsgX86_64Branch0
import Proofs.RpcMsgX86_64Branch3

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem gate (e : Boundary rights c s) :
    ∃ u, Segment rights c.base s (gateEvents c) u ∧
      At c s u (c.base+125) ∧ Untouched c.a (view s.mem) (view u.mem) ∧ Contents c.a.q c.frame (view u.mem) 0 {} := by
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
  have sw : Untouched c.a (view s.mem) (view k.mem) := by rw [mk];exact safe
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

theorem checkName (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (h : At c s t (c.base+380)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Segment rights c.base t (checkEvents c f) u ∧ (view u.mem) = (view t.mem) ∧
      if absent f then At c s u (c.base+1211) else At c s u (c.base+411) ∧
        u.regs.r10 = word f.topic.size := by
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

end Libp2p.RpcMsg.X86_64
