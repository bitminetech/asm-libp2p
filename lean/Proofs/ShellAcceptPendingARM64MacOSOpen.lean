import Proofs.ShellAcceptPendingARM64MacOSPreserve
import Proofs.ShellAcceptPendingARM64MacOSReady
namespace Libp2p.ShellAcceptPending.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


structure Received (b : Word) (s : State) (q : Request) (slot : Word) (d : Reply) (v : State) : Prop where
  atResult : StateAt b s 152 v.mem v
  current : cursor s q v
  pointer : v.readReg64 (.gpr 23) = dest s q
  place : v.readReg64 (.gpr 22) = slot
  code : v.mem.read64 (frame s+200) = d.result
  stable : Stable (Temporary s q) (initial s) v.mem
  source : sourceValue s v.mem = d.peer
  limit : d.result.toNat < 2^63 → d.peer.extent.toNat ≤ 128

theorem receive (e : Boundary b s q) (service : ServiceMap b s q)
    {slot : Word} (h : StateAt b s 100 (initial s) v) (c : cursor s q v)
    (ptr : v.readReg64 (.gpr 23) = dest s q) (place : v.readReg64 (.gpr 22) = slot)
    {next : Next} (go : ∀ d t, Received b s q slot d t → next d t) :
    ∃ u, Single b v (acceptTrace b s) u ∧ Opened b s q u next := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk8
  obtain ⟨u,path,ip,live,held,stk,back,cur,pointed,atSlot,mem,fd,paddr,len⟩ :=
    acceptStep e (localOnly loc) h c ptr place
  have args : ReadyArgs s q u := ⟨fd,paddr,len⟩
  have area : Stable (Temporary s q) (initial s) u.mem := by
    rw [mem]
    exact widen (acceptWorkspace s q (initial s) b) (fun _ w => .inl w)
  have safe := thenWrite (localOnly loc) (widen area (fun _ h => h.inside))
  obtain ⟨entry,listener⟩ := openBoundary service safe args stk back live ip mem
  refine ⟨u,path,args,listener,entry,?_⟩
  have nested (post : Memory → ShellAcceptOne.ARM64.MacOS.Post)
      (valid : ∀ snap, ShellAcceptOne.ARM64.MacOS.Pending.Valid snap (post snap)) :
      ShellAcceptOne.ARM64.MacOS.PendingRun q.errnoCell (acceptPC b) u post :=
    ShellAcceptOne.ARM64.MacOS.Pending.assemble post valid q.errnoCell (acceptPC b) u entry
  refine nested _ ?_
  intro snap tls base x t ans count complete tlsEq baseEq eq
  subst tls base x
  obtain ⟨abi,out,frameOK,peerOK,_⟩ := complete
  refine ⟨abi,out,peerOK,?_⟩
  intro limit
  have keep : Kept u t := abi.1
  have change : Stable (Temporary s q) u.mem t.mem :=
    widen frameOK (service.footprint u args stk)
  have value : t.mem.read64 (frame s+200) = ans.result := by
    have key : ShellAcceptOne.ARM64.MacOS.context u = desc s + 136 := fd
    simpa [key,desc,BitVec.add_assoc] using out.2.1
  have sp : t.sp = frame s := by
    exact abi.2.2.1.trans stk
  apply go
  exact ⟨⟨abi.2.1.trans back,abi.2.2.2,sp,held.combine keep,rfl⟩,
    cur.keep keep,(keep.1 23 (by decide) (by decide)).trans pointed,
    (keep.1 22 (by decide) (by decide)).trans atSlot,value,
    thenWrite area change,(sourceAccepted args snap peerOK).value,limit⟩

end Libp2p.ShellAcceptPending.ARM64.MacOS
