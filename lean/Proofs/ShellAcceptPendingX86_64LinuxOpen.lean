import Proofs.ShellAcceptPendingX86_64LinuxReady
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


structure Received (b : Word) (s : Cpu) (q : Request) (slot : Word) (d : Reply) (v : Cpu) : Prop where
  atResult : StateAt b s 138 v.mem v
  current : cursor s q v
  pointer : v.regs.r14 = dest s q
  place : v.regs.r13 = slot
  code : v.regs.rax = d.result
  stable : Stable (Temporary s q) (initial s) v.mem
  source : sourceValue s v.mem = d.peer
  limit : d.result.toNat < 2^63 → d.peer.extent.toNat ≤ 128

theorem receive (e : Boundary r b s q) (service : ServiceMap r b s q)
    {slot : Word} (h : StateAt b s 97 (initial s) v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest s q) (place : v.regs.r13 = slot)
    {next : Next} (go : ∀ d t, Received b s q slot d t → next d t) :
    ∃ u, Single r b v (acceptTrace b s) u ∧ Opened r b s q u next := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk6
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

    exact service j n fit
  intro t reply
  have change : Stable (Temporary s q) u.mem t.mem := by
    intro x free
    apply reply.changes
    rintro ⟨j,hj,rfl⟩
    exact free (.inl (sourceStack s j hj))
  have keep := reply.keep
  apply go
  exact ⟨⟨reply.resume.trans back,reply.live,reply.stack.trans stk,held.combine keep,rfl⟩,
    cur.keep keep,keep.2.2.2.2.1.trans pointed,
    keep.2.2.2.1.trans atSlot,rfl,
    thenWrite area change,rfl,reply.limit⟩

end Libp2p.ShellAcceptPending.X86_64.Linux
