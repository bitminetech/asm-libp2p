import Proofs.ShellAcceptOneX86_64MacOSEqual
import Proofs.ShellAcceptPendingX86_64MacOSReady
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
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
  atResult : StateAt b s 191 v.mem v
  current : cursor s q v
  pointer : v.regs.r14 = dest s q
  place : v.regs.r13 = slot
  code : v.mem.readSize .q (frame s+184) = d.result
  stable : Stable (Temporary s q) (initial s) v.mem
  source : sourceValue s v.mem = d.peer
  limit : d.result.toNat < 2^63 → d.peer.extent.toNat ≤ 128

theorem receive (e : Boundary r b s q) (service : ServiceMap r b s q)
    {slot : Word} (h : StateAt b s 97 (initial s) v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest s q) (place : v.regs.r13 = slot)
    {next : Next} (go : ∀ d t, Received b s q slot d t → next d t) :
    ∃ u, Single r b v (acceptTrace b s) u ∧ Opened r b s q u next := by
  have loc : Stable (stack s) s.mem (initial s) := spillOk6
  obtain ⟨u,path,ip,live,held,stk,back,cur,pointed,atSlot,mem,fd,paddr,len⟩ :=
    acceptStep e (localOnly loc) h c ptr place
  have args : ReadyArgs s q u := ⟨fd,paddr,len⟩
  have area : Stable (Temporary s q) (initial s) u.mem := by
    rw [mem]
    exact widen (acceptWorkspace s q (initial s) b) (fun _ w => .inl w)
  have safe := thenWrite (localOnly loc) (widen area (fun _ h => h.inside))
  obtain ⟨entry,listener⟩ := openBoundary service safe args stk back live ip mem
  refine ⟨u,path,args,listener,entry,?_⟩
  have nested (post : Mem → ShellAcceptOne.X86_64.MacOS.Post)
      (valid : ∀ snap, ShellAcceptOne.X86_64.MacOS.Valid snap (post snap)) :
      ShellAcceptOne.X86_64.MacOS.PendingRun r q.errnoCell (acceptPC b) u post :=
    ShellAcceptOne.X86_64.MacOS.assemble post valid r q.errnoCell (acceptPC b) u entry
  refine nested _ ?_
  intro snap tls base x t ans count complete tlsEq baseEq eq
  subst tls base x
  obtain ⟨abi,out,frameOK,peerOK,_⟩ := complete
  refine ⟨abi,out,peerOK,?_⟩
  intro limit
  have keep : Kept u t := abi.1
  have change : Stable (Temporary s q) u.mem t.mem :=
    widen (P := ShellAcceptOne.X86_64.MacOS.owned q.errnoCell u) frameOK (service.footprint u args stk)
  have value : t.mem.readSize .q (frame s+184) = ans.result := by
    have key : ShellAcceptOne.X86_64.MacOS.context u = desc s + 136 := fd
    simpa [key,desc,BitVec.add_assoc] using out.2.1
  have sp : t.regs.rsp = frame s := by
    rw [abi.2.2.1,stk,link,BitVec.sub_add_cancel]
  apply go
  exact ⟨⟨abi.2.1.trans back,abi.2.2.2,sp,held.combine keep,rfl⟩,
    cur.keep keep,keep.2.2.2.2.1.trans pointed,
    keep.2.2.2.1.trans atSlot,value,
    thenWrite area change,(sourceAccepted args snap peerOK).value,limit⟩

end Libp2p.ShellAcceptPending.X86_64.MacOS
