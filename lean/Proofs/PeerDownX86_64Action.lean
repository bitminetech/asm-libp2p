import Proofs.PeerDownX86_64Reserved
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
set_option maxHeartbeats 700000


theorem actionEnd {rights : ShellEvent.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : ShellEvent.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

def staged (c : Call) (x : Word) := early c x ∨ c.a.actionBytes x
theorem stagedOwned (x : Word) (h : staged c x) : c.owned x :=
  Or.elim h (earlyOwned _) fun ha => .inr (.inr (.inl ha))

theorem action (e : Boundary rights c s) (h : At c s t (c.base+36))
    (d : Stable (early c) s.mem t.mem) (slots : Slots c s t.mem) :
    ∃ m u, Segment rights c.base t (prepareActionEvents c) m ∧
      ShellEvent.X86_64.Boundary (actionRights rights) (c.base-92816) m c.a.q.action ∧
      (ptr m = c.a.actions ∧ arg m = c.work ∧ m.regs.rsp = c.frame-8) ∧
      m.mem = (poke (poke (poke t.mem (c.frame) (80)) (c.frame+8) (8)) (c.frame-8) (c.base+66)) ∧
      ActionReserve.X86_64.Run (actionRights rights) (c.base-92816) m u c.a.q.action ∧
      At c s u (c.base+66) ∧ u.mxcsr = t.mxcsr ∧
      u.regs.rax = ShellEvent.status c.a.q.action ∧
      u.mem = reserved c m ∧ Slots c s u.mem ∧ Stable (staged c) s.mem u.mem ∧
      (ShellEvent.Fits c.a.q.action → peek u.mem (c.a.actions+16) =
        word (ShellEvent.newCount c.a.q.action)) := by
  obtain ⟨m,pre,held,pc,sp,mem,flags,addr,query⟩ := prepareAction e h slots
  obtain ⟨d1,sl,size,kind,linkWord⟩ := actionFrame (u:=m) e slots mem
  have before := thenWrite d (widen d1 (fun _ => Or.inl))
  have link : ret m = c.base+66 := by unfold ret;rw [sp];exact linkWord
  have entry := e.actionEnvironment m (same held.stable) pc held.live sp link addr query
    e.geometry.action (headerBefore e before) size kind
  obtain ⟨u,run,_,status,live,stack,keep,out⟩ := ShellEvent.X86_64.call entry
  have eq : u.mem = reserved c m := by
    change m.regs.rdi = _ at addr
    unfold ShellEvent.X86_64.expected at out
    rw [addr] at out;exact out
  obtain ⟨d2,count⟩ := reservedFrame (t:=m) (u:=u) e eq
  have after : Stable (staged c) s.mem u.mem :=
    thenWrite (widen before (fun _ => Or.inl)) (widen d2 (fun _ => Or.inr))
  have stable := widen after stagedOwned
  obtain ⟨bx,bp,r12,r13,r14,r15,_,fs,gs,xmm,mx,mm⟩ := keep
  refine ⟨m,u,pre,entry,⟨addr,query,sp⟩,mem,run,⟨?_,(actionEnd run).trans link,?_⟩,
    mx.trans flags,status,eq,actionSlots e d2 sl,after,count⟩
  · apply move held live stable
    simp only [ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xmm,mm]
  · rw [stack,sp];bv_omega

end Libp2p.PeerDown.X86_64
