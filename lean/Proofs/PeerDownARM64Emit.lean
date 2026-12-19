import Proofs.PeerDownARM64Carry
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem emit (e : Boundary c s) (h : At c s t (c.base+56))
    (d : Stable (staged c) s.mem t.mem) (slots : Slots c s t.mem)
    (room : ShellEvent.Fits c.a.q.action) (count : peek t.mem (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) :
    ∃ v m u, Segment c.base t (publishEvents c) v ∧
      Segment c.base v (copyJobEvents c) m ∧
      Copy.ARM64.Entry (c.base-90320) m 48 48 ∧ (ptr m = c.work ∧ arg m = c.a.source ∧ m.readReg64 .x2 = c.a.target) ∧
      m.mem = (poke (poke (poke (poke (poke (poke v.mem (c.frame+48) (0)) (c.frame+56) (48)) (c.frame+64) (48)) (c.frame+72) (0)) (c.frame+80) (0)) (c.frame+88) (word c.a.q.id.length)) ∧
      Copy.ARM64.Serial (c.base-90320) m u ∧
      v.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧
      Descriptor c.a (peek m.mem) c.work ∧
      Copy.ARM64.readJob m = jobWords c.a ∧
      ptr u = 0 ∧
      CopyView c.a m.mem.read8 u.mem.read8 ∧
      Delivered c.a (u.mem.read8) ∧
      At c s u (c.base+132) ∧
      u.fpsr = t.fpsr ∧ Slots c s u.mem ∧ Stable (staged c) s.mem u.mem := by
  obtain ⟨v,first,hv,edits,fv,peer,size,record⟩ :=
    publish e h slots (sourceWords e d) room count
  have d1 := recordFrame (t:=t) (u:=v) e room edits
  have sl1 := actionSlots e d1 slots
  obtain ⟨m,second,held,pc,spm,mem,fm,work,src,dst,link⟩ := copyJob e hv peer size record
  obtain ⟨d2,sl2,w0,w1,w2,w3,w4,w5⟩ := jobFrame (u:=m) e sl1 mem
  have desc : Descriptor c.a (peek m.mem) c.work := by
    simp only [Descriptor,Call.work,BitVec.add_assoc];exact ⟨w0,w1,w2,w3,w4,w5⟩
  have job := jobRead work desc
  have before : Stable (staged c) s.mem m.mem :=
    thenWrite (thenWrite d (widen d1 (fun _ => Or.inr))) (widen d2 (fun _ h => .inl (.inl h)))
  have entry := e.copyEnvironment m (same held.stable) pc held.live spm link work src dst room desc e.geometry.idFits
  obtain ⟨u,run,abi,status,mixed,view⟩ := actualCopy e entry job src dst
  have d3 : Stable c.a.actionBytes m.mem u.mem := mixed.symm ▸ mixedFrame e.geometry room m.mem
  have after := thenWrite before (widen d3 (fun _ => Or.inr))
  have full := widen after stagedOwned
  obtain ⟨ip,ok,rest,regs⟩ := abi
  have stack := congrArg State.sp rest
  have fp := congrArg State.fpsr rest
  have ambientEq : ambient u = ambient m := by
    unfold Copy.ARM64.Rest ambient State.setStatus at rest
    unfold ambient
    simp only [ok,held.live]
    exact rest
  refine ⟨v,m,u,first,second,entry,⟨work,src,dst⟩,mem,run,edits,desc,job,status,view,deliver e.geometry room (originalId e before) view,
    ⟨?_,ip.trans link,Eq.trans stack spm⟩,Eq.trans fp (fm.trans fv),actionSlots e d3 sl2,after⟩
  apply move held ok full
  · unfold ScoreMeshLeave.ARM64.retained;rw [ambientEq]
  · intro j hj _ _
    exact regs j (by omega)
  · intro j _ _
    have w := congrArg (fun q : State => q.readVReg128 j) ambientEq
    exact w

end Libp2p.PeerDown.ARM64
