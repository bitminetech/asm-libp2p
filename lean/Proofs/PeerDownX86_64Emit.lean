import Proofs.PeerDownX86_64Carry
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem emit (e : Boundary rights c s) (h : At c s t (c.base+71))
    (d : Stable (staged c) s.mem t.mem) (slots : Slots c s t.mem)
    (room : ShellEvent.Fits c.a.q.action) (count : peek t.mem (c.a.actions+16) =
      word (ShellEvent.newCount c.a.q.action)) :
    ∃ v m u, Segment rights c.base t (publishEvents c) v ∧
      Segment rights c.base v (copyJobEvents c) m ∧
      Copy.X86_64.Entry (c.base-94480) m 48 48 ∧ (ptr m = c.work ∧ arg m = c.a.source ∧ m.regs.rdx = c.a.target ∧ m.regs.rsp = c.frame-8) ∧
      m.mem = (poke (poke (poke (poke (poke (poke (poke v.mem (c.frame) (0)) (c.frame+8) (48)) (c.frame+16) (48)) (c.frame+24) (0)) (c.frame+32) (0)) (c.frame+40) (word c.a.q.id.length)) (c.frame-8) (c.base+181)) ∧
      Copy.X86_64.Serial (c.base-94480) m u ∧
      v.mem = (poke (poke t.mem (c.a.record+16) (handle c.a.q)) (c.a.record+24) (word c.a.q.id.length)) ∧
      Descriptor c.a (peek m.mem) c.work ∧
      Copy.X86_64.readJob m = jobWords c.a ∧
      u.regs.rax = 0 ∧
      CopyView c.a m.mem.read u.mem.read ∧
      Delivered c.a (u.mem.read) ∧
      At c s u (c.base+181) ∧
      u.mxcsr = t.mxcsr ∧ Slots c s u.mem ∧ Stable (staged c) s.mem u.mem := by
  obtain ⟨v,first,hv,edits,fv,peer,size,record⟩ :=
    publish e h slots (sourceWords e d) room count
  have d1 := recordFrame (t:=t) (u:=v) e room edits
  have sl1 := actionSlots e d1 slots
  obtain ⟨m,second,held,pc,spm,mem,fm,work,src,dst⟩ := copyJob e hv peer size record
  obtain ⟨d2,sl2,w0,w1,w2,w3,w4,w5,linkWord⟩ := jobFrame (u:=m) e sl1 mem
  have desc : Descriptor c.a (peek m.mem) c.work := by
    exact ⟨w0,w1,w2,w3,w4,w5⟩
  have job := jobRead work desc
  have link : ret m = (c.base+181) := by unfold ret;rw [spm];exact linkWord
  have before : Stable (staged c) s.mem m.mem :=
    thenWrite (thenWrite d (widen d1 (fun _ => Or.inr))) (widen d2 (fun _ h => .inl (.inl h)))
  have entry := e.copyEnvironment m (same held.stable) pc held.live spm link work src dst room desc e.geometry.idFits
  obtain ⟨u,run,abi,status,extra,view⟩ := actualCopy e entry job src dst
  have d3 := copyFrame (t:=m) (u:=u) e room view
  have after := thenWrite before (widen d3 (fun _ => Or.inr))
  have full := widen after stagedOwned
  obtain ⟨ip,ok,stack,bx,bp,r12,r13,r14,r15,_⟩ := abi
  simp only [Copy.X86_64.extraState,Prod.mk.injEq] at extra
  obtain ⟨fs,gs,xmm,mx,mm⟩ := extra
  refine ⟨v,m,u,first,second,entry,⟨work,src,dst,spm⟩,mem,run,edits,desc,job,status,view,deliver e.geometry room (originalId e before) view,
    ⟨?_,ip.trans link,?_⟩,mx.trans (fm.trans fv),actionSlots e d3 sl2,after⟩
  · apply move held ok full
    simp only [ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xmm,mm]
  · rw [stack,spm];bv_omega

end Libp2p.PeerDown.X86_64
