import Proofs.RpcPartialX86_64Pack
import Proofs.RpcPartialX86_64Gate
import Models.RpcPartialX86_64GatePath
import Proofs.RpcPartialX86_64Branch0
import Proofs.RpcPartialX86_64Branch3

namespace Libp2p.RpcPartial.X86_64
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
      if off c.a.q then At c s u (c.base+994) ∧ Untouched c.a (view s.mem) (view u.mem) else At c s u (c.base+183) ∧ Untouched c.a (view s.mem) (view u.mem) ∧ Contents c.a.q c.frame (view u.mem) 0 {} := by
  have g := e.geometry
  have data := initialData e
  obtain ⟨t,rt,ht,safe,in0,in1,_,_⟩ := enter e
  have cfg := g.atHeader 1216 (by decide)
  obtain ⟨v,rv,hv,mv,a0,a1,a4⟩ := getConfig e ht in0 in1 cfg ((safe.wordAt cfg).trans data.enabled)
  by_cases enabled : c.a.q.enabled = 0
  · obtain ⟨u,ru,hu,mu⟩ := disabledYes e hv a4 enabled
    refine ⟨u,?_,?_⟩
    · rw [gateEvents,if_pos enabled,List.append_nil]
      exact (rt.append rv).append ru
    · rw [if_pos (show off c.a.q from .inl enabled),mu,mv]
      exact ⟨hu,safe⟩
  obtain ⟨d,rd,hd,md,d0,d1⟩ := disabledNo e hv a4 enabled
  have sd : Untouched c.a (view s.mem) (view d.mem) := by rw [md,mv];exact safe
  have req : (c.a.input,24) ∈ c.a.buffers := by simp [Args.buffers]
  have first := Args.firstWord req (by decide)
  have tab := g.atHeader 1328 (by decide)
  obtain ⟨k,rk,hk,mk,k1,k4,k5⟩ := peerAddress e hd (d0.trans a0) (d1.trans a1)
    first ((sd.wordAt first).trans data.peer) tab ((sd.wordAt tab).trans data.peers)
  have addr : word c.a.q.peers + c.a.state + word c.a.q.peer * 184#64 = c.a.peer := by
    simp only [Args.peer,word,BitVec.ofNat_add,BitVec.ofNat_mul]
    rw [BitVec.add_comm _ c.a.state,BitVec.add_assoc]
  rw [addr] at k4
  have extent := g.peers
  have region : (c.a.state,c.a.extent) ∈ c.a.buffers := by simp [Args.buffers]
  have cap : c.a.readWord (c.a.peer+72) := by
    intro x hx
    exact Args.data_of region (covers.slice (i:=c.a.q.peers+c.a.q.peer*184)
      (covers.slice (i:=72) (m:=80) hx (by decide)) (by omega))
  have sk : Untouched c.a (view s.mem) (view k.mem) := by rw [mk];exact sd
  obtain ⟨l,rl,hl,ml,l1,l4,l5,l7⟩ := peerMask e hk k1 k4 k5 cap ((sk.wordAt cap).trans data.capability)
  by_cases allowed : c.a.q.capability &&& 64 = 0
  · obtain ⟨u,ru,hu,mu⟩ := unsupportedYes e hl l7 allowed
    refine ⟨u,?_,?_⟩
    · rw [gateEvents,if_neg enabled,if_pos allowed,List.append_nil]
      exact ((rt.append rv).append rd).append ((rk.append rl).append ru)
    · rw [if_pos (show off c.a.q from .inr allowed),mu,ml]
      exact ⟨hu,sk⟩
  obtain ⟨w,rw0,hw,mw,w1,w4,w5⟩ := unsupportedNo e hl l7 allowed
  have sw : Untouched c.a (view s.mem) (view w.mem) := by rw [mw,ml];exact sk
  have gen := Args.access (i:=c.a.q.peers+c.a.q.peer*184) region (by omega)
  have offs := Args.access (i:=8) req (by decide)
  have len := Args.access (i:=16) req (by decide)
  obtain ⟨y,ry,hy,my⟩ := rememberPeer e hw (w1.trans l1) (w4.trans l4) (w5.trans l5)
    gen ((sw.wordAt gen).trans data.generation) offs ((sw.wordAt offs).trans data.offset)
    len ((sw.wordAt len).trans data.length)
  obtain ⟨u,ru,hu,mu⟩ := emptyFields e hy
  refine ⟨u,?_,?_⟩
  · rw [gateEvents,if_neg enabled,if_neg allowed]
    exact ((rt.append rv).append rd).append (((rk.append rl).append rw0).append (ry.append ru))
  · rw [if_neg (show ¬off c.a.q from fun h => h.elim enabled allowed),mu,my]
    exact ⟨hu,((((((((((((sw.trans ((workspace e).write _ 48 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 56 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 64 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 72 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 80 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 88 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 112 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 120 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 128 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 136 (by decide) (by decide) (by decide) _)),initialContents _ _ _⟩

theorem checkName (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (h : At c s t (c.base+436)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Segment rights c.base t (checkEvents c f) u ∧ (view u.mem) = (view t.mem) ∧
      if absent f then At c s u (c.base+994) else At c s u (c.base+482) ∧
        u.regs.r10 = word f.topic.size := by
  have fit := e.geometry.fit
  have gs := b.group.1
  have ts := b.topic.1
  obtain ⟨v,rv,hv,mv,v5⟩ := getGroup e h data.group
  by_cases group : f.group.start = 0
  · obtain ⟨u,ru,hu,mu⟩ := absentGroupYes e hv v5 (by simp [position,group])
    refine ⟨u,?_,mu.trans mv,?_⟩
    · rw [checkEvents,if_pos group,List.append_nil];exact rv.append ru
    · rw [if_pos (show absent f from .inl group)];exact hu
  have ne : position c.a.q f.group ≠ 0 := by
    rw [position,if_neg group]
    intro eq
    have hz := congrArg BitVec.toNat eq
    simp [word] at hz
    omega
  obtain ⟨w,rw0,hw,mw⟩ := absentGroupNo e hv v5 ne
  obtain ⟨y,ry,hy,my,y6⟩ := getSize e hw (x:=word f.topic.size) (by rw [mw,mv]; exact data.nameLen)
  by_cases empty : f.topic.size = 0
  · obtain ⟨u,ru,hu,mu⟩ := emptyTopicYes e hy y6 (by simp [word,empty])
    refine ⟨u,?_,mu.trans (my.trans (mw.trans mv)),?_⟩
    · rw [checkEvents,if_neg group,if_pos empty,List.append_nil]
      exact (rv.append rw0).append (ry.append ru)
    · rw [if_pos (show absent f from .inr (.inl empty))];exact hu
  have value : (word f.topic.size).toNat = f.topic.size := by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nz : word f.topic.size ≠ 0 := fun he => empty (value.symm.trans (congrArg BitVec.toNat he))
  obtain ⟨d,rd,hd,md,d6⟩ := emptyTopicNo e hy y6 nz
  by_cases big : 256 < f.topic.size
  · obtain ⟨u,ru,hu,mu⟩ := longTopicYes e hd (d6.trans y6) (by
      change 257 ≤ (word f.topic.size).toNat;omega)
    refine ⟨u,?_,mu.trans (md.trans (my.trans (mw.trans mv))),?_⟩
    · rw [checkEvents,if_neg group,if_neg empty]
      exact (rv.append rw0).append ((ry.append rd).append ru)
    · rw [if_pos (show absent f from .inr (.inr big))];exact hu
  obtain ⟨u,ru,hu,mu,u6⟩ := longTopicNo e hd (d6.trans y6) (by
    change (word f.topic.size).toNat < 257;omega)
  refine ⟨u,?_,mu.trans (md.trans (my.trans (mw.trans mv))),?_⟩
  · rw [checkEvents,if_neg group,if_neg empty]
    exact (rv.append rw0).append ((ry.append rd).append ru)
  · rw [if_neg (show ¬absent f by simp [absent,group,empty,big])]
    exact ⟨hu,u6.trans (d6.trans y6)⟩

end Libp2p.RpcPartial.X86_64
