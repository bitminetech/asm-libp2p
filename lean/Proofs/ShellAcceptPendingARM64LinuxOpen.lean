import Proofs.ShellAcceptPendingARM64LinuxReady
namespace Libp2p.ShellAcceptPending.ARM64.Linux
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
  atResult : StateAt b s 136 v.mem v
  current : cursor s q v
  pointer : v.readReg64 (.gpr 23) = dest s q
  place : v.readReg64 (.gpr 22) = slot
  code : v.readReg64 .x0 = d.result
  stable : Stable (Temporary s q) (initial s) v.mem
  source : sourceValue s v.mem = d.peer
  limit : d.result.toNat < 2^63 → d.peer.extent.toNat ≤ 128

theorem receive (e : Boundary b s q) (service : ServiceMap b s q)
    {slot : Word} (h : StateAt b s 100 (initial s) v) (c : cursor s q v)
    (ptr : v.readReg64 (.gpr 23) = dest s q) (place : v.readReg64 (.gpr 22) = slot)
    {next : Next} (go : ∀ d t, Received b s q slot d t → next d t) :
    ∃ u, Single b v (acceptTrace b s) u ∧ Opened b s q u next := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk8
  obtain ⟨u,path,ip,live,held,stk,back,cur,pointed,atSlot,mem,fd,paddr,len,flags,number⟩ :=
    acceptStep e (localOnly loc) h c ptr place
  have args : ReadyArgs s q u := ⟨fd,paddr,len⟩
  have area : Stable (Temporary s q) (initial s) u.mem := by
    rw [mem]
    exact widen (acceptWorkspace s q (initial s) b) (fun _ w => .inl w)
  have safe := thenWrite (localOnly loc) (widen area (fun _ h => h.inside))
  have native := acceptReady e safe ip live stk back
  refine ⟨u,path,args,native,flags,number,?_,?_,?_⟩
  · rw [mem]
    exact acceptWords s q (initial s) (acceptRet b)
  · intro j n fit
    rw [safe.2.2.1]
    exact service j n fit
  intro t reply
  have change : Stable (Temporary s q) u.mem t.mem := by
    refine ⟨reply.perms,reply.readable,reply.writable,?_⟩
    intro x free
    apply reply.changes
    rintro ⟨⟨j,hj⟩,rfl⟩
    exact free (.inl (sourceStack s j hj))
  have keep := reply.keep
  apply go
  exact ⟨⟨reply.resume.trans back,reply.live,reply.stack.trans stk,held.combine keep,rfl⟩,
    cur.keep keep,(keep.1 23 (by decide) (by decide)).trans pointed,
    (keep.1 22 (by decide) (by decide)).trans atSlot,rfl,
    thenWrite area change,rfl,reply.limit⟩

end Libp2p.ShellAcceptPending.ARM64.Linux
