import Proofs.ShellListenARM64LinuxReply
namespace Libp2p.ShellListen.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

variable {fd : Word}

theorem invokeOpenSocket (e : Boundary b s q)
    (act : Arrived b s q 80 v) (domain : v.readReg64 .x0 = family .linux q)
    (next : State → Prop) (go : ∀ t, Arrived b s q 104 t → t.readReg64 (.gpr 22) = family .linux q → next t) :
    DoOpenSocket b s q v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3⟩ :=
    openSocketStep e (act.prep.safe e) act.step act.cur domain
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork openSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨openSocketReady e safe ip live stk back,a0,a1,a2,a3⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 104 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t atRet ((keep.1 22 (by decide) (by decide)).trans len1)

theorem invokeListenOpt (e : Boundary b s q)
    (act : Active b s q fd 116 v) (domain : v.readReg64 (.gpr 22) = family .linux q)
    (next : State → Prop) (go : ∀ t, Active b s q fd 152 t → t.readReg64 (.gpr 22) = family .linux q → next t) :
    DoListenOpt b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,dom,mem,a0,a1,a2,a3,a4,a5⟩ :=
    listenOptStep e (act.prep.safe e) act.step act.cur fd act.socket domain
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenOptMemOk
  have safe := prep.safe e
  have words := listenOptWords b s q v.mem
  refine ⟨u,path,⟨listenOptReady e safe ip live stk back,a0,a1,a2,a3,a4,a5,?_,?_⟩,?_⟩
  · rw [mem]; exact words
  · exact safe.2.1 _ _ (e.scratch 200 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 152 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ ((keep.1 22 (by decide) (by decide)).trans dom)

theorem invokeV6 (e : Boundary b s q)
    (act : Active b s q fd 160 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 196 t → next t) :
    DoV6 b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3,a4,a5⟩ :=
    v6Step e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork v6MemOk
  have safe := prep.safe e
  have words := v6Words b s q v.mem
  refine ⟨u,path,⟨v6Ready e safe ip live stk back,a0,a1,a2,a3,a4,a5,?_,?_⟩,?_⟩
  · rw [mem]; exact words
  · exact safe.2.1 _ _ (e.scratch 200 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 196 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeBindSocket (e : Boundary b s q) (g : Grants s q)
    (act : Active b s q fd 212 v)
    (size : v.mem.read64 (desc s+128) = ShellSockaddr.resultLength q.address)
    (next : State → Prop) (go : ∀ t, Active b s q fd 232 t → next t) :
    DoBindSocket b s q fd v.mem v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3⟩ :=
    bindSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork bindSocketMemOk
  have safe := prep.safe e
  rw [size] at a2
  refine ⟨u,path,⟨bindSocketReady e safe ip live stk back,a0,a1,a2,a3,?_,?_⟩,?_⟩
  · rw [mem]; exact payload s q v.mem b
  · exact safe.2.1 _ _ g.nativeRead
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 232 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeListenSocket (e : Boundary b s q)
    (act : Active b s q fd 240 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 256 t → next t) :
    DoListenSocket b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2⟩ :=
    listenSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨listenSocketReady e safe ip live stk back,a0,a1,a2⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 256 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeLocalName (e : Boundary b s q) (g : Grants s q)
    (act : Active b s q fd 264 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 292 t → (¬rejected (t.readReg64 .x0) → (sourceValue s t.mem).extent.toNat ≤ 128) → next t) :
    DoLocalName b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3⟩ :=
    localNameStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork localNameMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨localNameReady e safe ip live stk back,a0,a1,a2,a3,?_,?_,?_,?_⟩,?_⟩
  · rw [mem,desc,BitVec.add_assoc]; exact localNameWords b s q v.mem
  · rw [safe.2.2.1];exact g.nativeWrite
  · exact safe.2.1 _ _ g.capacityRead
  · rw [safe.2.2.1];exact g.capacityWrite
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 292 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ (reply.length rfl)

theorem invokeCloseSocket (e : Boundary b s q)
    (act : Active b s q fd 352 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 368 t → t.readReg64 (.gpr 23) = -(v.readReg64 .x0) → next t) :
    DoCloseSocket b s q fd (-(v.readReg64 .x0)) v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,err,mem,a0,a1⟩ :=
    closeSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork closeSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨closeSocketReady e safe ip live stk back,a0,a1,err⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 368 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ ((keep.1 23 (by decide) (by decide)).trans err)

end Libp2p.ShellListen.ARM64.Linux
