import Proofs.PeerReleaseARM64Equal
import Proofs.PeerDownARM64ReleaseJob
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


theorem releaseTouches (x : Word) (h : covers (c.a.peer+4) 4 x ∨ covers c.a.child.cell c.a.q.release.span x) :
    c.a.cleaned x := by
  rcases h with ⟨i,hi,rfl⟩|row
  · apply Args.cleanWord (x:=c.a.peer) (.inl rfl)
    exact ⟨4 + i,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact .inr row

theorem releaseRead (m : Memory) (row out : Word) (q : PeerRelease.Request)
    (a : Word) (k : Nat) (ok : m.canRead a k = true) :
    (PeerRelease.reference Memory.write32 Memory.write64 row out q m).canRead a k = true := by
  have clear (i n : Nat) (w : Memory) (h : w.canRead a k = true) :
      (PeerRelease.clear Memory.write64 row i w n).canRead a k = true := by
    induction n generalizing i w with
    | zero => exact h
    | succ n ih =>
      rw [PeerRelease.clear];apply ih
      exact PeerEvict.ARM64.writeWordReadable _ _ _ h
  unfold PeerRelease.reference
  apply clear
  unfold Memory.write32
  repeat apply PeerEvict.ARM64.writeByteReadable
  exact ok

theorem release (e : Boundary c s) (h : At c s t (c.base+208))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer)
    (slots : Slots c s t.mem) (old : Original c.a (peek t.mem)) :
    ∃ m u, Segment c.base t (releaseJobEvents c) m ∧
      PeerRelease.ARM64.CallBoundary (c.base-57824) m c.a.q.release ∧ (ptr m = c.work ∧ arg m = c.a.child.cell ∧ m.readReg64 .x2 = c.a.peer) ∧
      PeerRelease.ARM64.Run (c.base-57824) m u c.a.q.release ∧
      At c s u (c.base+232) ∧ u.fpsr = t.fpsr ∧
      ptr u = 0 ∧
      u.mem = PeerRelease.reference Memory.write32 poke c.a.child.cell c.a.peer c.a.q.release m.mem ∧ Slots c s u.mem ∧
      Stable c.stackBytes t.mem m.mem ∧ Stable c.a.cleaned m.mem u.mem ∧
      m.mem = (poke t.mem (c.frame+48) (word c.a.q.release.count)) := by
  obtain ⟨m,pre,held,pc,sp,mem,flags,work,row,out,link⟩ := releaseJob e h state req peer old
  obtain ⟨d1,sl,count⟩ := releaseJobFrame (u:=m) e slots mem
  have entry := e.releaseEnvironment m (same held.stable) pc held.live sp link work row out
    e.geometry.release count
  let u := PeerRelease.ARM64.roll m (PeerRelease.ARM64.callSites c.a.q.release)
  obtain ⟨loc,ip,status,memory,ready,traceEq⟩ := PeerRelease.ARM64.call_execution entry
  have run : PeerRelease.ARM64.Run (c.base-57824) m u c.a.q.release := by
    have seen := loc.observed
    rw [traceEq] at seen;exact seen
  obtain ⟨ambientEq,regs⟩ := PeerRelease.ARM64.abi_roll m (PeerRelease.ARM64.callSites c.a.q.release)
  change m.readReg64 .x1 = _ at row
  have eq : u.mem = PeerRelease.reference Memory.write32 poke c.a.child.cell c.a.peer c.a.q.release m.mem := by
    unfold PeerRelease.ARM64.expected at memory
    rw [row,out] at memory;exact memory
  have d2 : Stable c.a.cleaned m.mem u.mem := by
    refine ⟨ready.perms,?_,ready.grants,?_⟩
    · rw [eq];exact releaseRead _ _ _ _
    intro b hb
    apply ready.outside
    unfold PeerRelease.ARM64.touched
    rw [row,out]
    rintro (⟨j,hj⟩|⟨j,hj⟩)
    · exact hb (releaseTouches b (.inl ⟨j.val,j.isLt,hj⟩))
    · exact hb (releaseTouches b (.inr ⟨j.val,j.isLt,hj⟩))
  have stable := thenWrite held.stable (widen d2 cleanOwned)
  have live : u.status = m.status := by
    have v := congrArg State.status ambientEq
    exact v
  have stack : u.sp = m.sp := by
    have v := congrArg State.sp ambientEq
    exact v
  have fp : u.fpsr = m.fpsr := by
    have v := congrArg State.fpsr ambientEq
    exact v
  refine ⟨m,u,pre,entry,⟨work,row,out⟩,run,⟨?_,ip.trans link,stack.trans sp⟩,fp.trans flags,status,eq,
    cleanSlots e d2 sl,d1,d2,mem⟩
  apply move held (live.trans held.live) stable
  · unfold ScoreMeshLeave.ARM64.retained;rw [show ambient u = ambient m from ambientEq]
  · intro j hj _ _
    apply regs j
    exact (by decide : ∀ j : BitVec 5, 16 ≤ j.toNat → j ∉ ([0,1,2,3,4,5,6] : List (BitVec 5))) j hj
  · intro j _ _
    have v := congrArg (fun q : State => q.readVReg128 j) ambientEq
    exact v


end Libp2p.PeerDown.ARM64
