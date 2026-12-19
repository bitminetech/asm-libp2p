import Proofs.PeerDownARM64Reserved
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
set_option maxHeartbeats 700000


def staged (c : Call) (x : Word) := early c x ∨ c.a.actionBytes x
theorem stagedOwned (x : Word) (h : staged c x) : c.owned x :=
  Or.elim h (earlyOwned _) fun ha => .inr (.inr (.inl ha))

theorem action (e : Boundary c s) (h : At c s t (c.base+28))
    (d : Stable (early c) s.mem t.mem) (slots : Slots c s t.mem) :
    ∃ m u, Segment c.base t (prepareActionEvents c) m ∧
      ShellEvent.ARM64.CallBoundary (c.base-88544) m c.a.q.action ∧
      (ptr m = c.a.actions ∧ arg m = c.work) ∧
      m.mem = (poke (poke t.mem (c.frame+48) (80)) (c.frame+56) (8)) ∧
      ActionReserve.ARM64.Run (c.base-88544) m u c.a.q.action ∧
      At c s u (c.base+52) ∧ u.fpsr = t.fpsr ∧
      ptr u = ShellEvent.status c.a.q.action ∧
      u.mem = reserved c m ∧ Slots c s u.mem ∧ Stable (staged c) s.mem u.mem ∧
      (ShellEvent.Fits c.a.q.action → peek u.mem (c.a.actions+16) =
        word (ShellEvent.newCount c.a.q.action)) := by
  obtain ⟨m,pre,held,pc,sp,mem,flags,addr,query,link⟩ := prepareAction e h slots
  obtain ⟨d1,sl,size,kind⟩ := actionFrame (u:=m) e slots mem
  have before := thenWrite d (widen d1 (fun _ => Or.inl))
  have entry := e.actionEnvironment m (same held.stable) pc held.live sp link addr query
    e.geometry.action (headerBefore e before) size (by simpa only [Call.work,BitVec.add_assoc] using kind)
  let u := ShellEvent.ARM64.roll m (ShellEvent.ARM64.callSites c.a.q.action)
  obtain ⟨loc,ip,status,out,traceEq⟩ := ShellEvent.ARM64.call_execution entry
  have run : ActionReserve.ARM64.Run (c.base-88544) m u c.a.q.action :=
    by
      have seen := loc.observed
      rw [traceEq] at seen
      exact seen
  obtain ⟨ambientEq,regs⟩ := ShellEvent.ARM64.abi_roll m (ShellEvent.ARM64.callSites c.a.q.action)
  have eq : u.mem = reserved c m := by
    change m.readReg64 .x0 = _ at addr
    unfold ShellEvent.ARM64.expected at out
    rw [addr] at out;exact out
  obtain ⟨d2,count⟩ := reservedFrame (t:=m) (u:=u) e eq
  have after : Stable (staged c) s.mem u.mem :=
    thenWrite (widen before (fun _ => Or.inl)) (widen d2 (fun _ => Or.inr))
  have stable := widen after stagedOwned
  have live : u.status = m.status := by
    have v := congrArg State.status ambientEq
    exact v
  have stack : u.sp = m.sp := by
    have v := congrArg State.sp ambientEq
    exact v
  have fp : u.fpsr = m.fpsr := by
    have v := congrArg State.fpsr ambientEq
    exact v
  refine ⟨m,u,pre,entry,⟨addr,query⟩,mem,run,⟨?_,ip.trans link,stack.trans sp⟩,fp.trans flags,status,eq,
    actionSlots e d2 sl,after,count⟩
  apply move held (live.trans held.live) stable
  · unfold ScoreMeshLeave.ARM64.retained;rw [show ambient u = ambient m from ambientEq]
  · intro j hj _ _
    apply regs j
    exact (by decide : ∀ j : BitVec 5, 16 ≤ j.toNat → j ∉ ([0,1,2,3,4,5,6] : List (BitVec 5))) j hj
  · intro j _ _
    have v := congrArg (fun q : State => q.readVReg128 j) ambientEq
    exact v

end Libp2p.PeerDown.ARM64
