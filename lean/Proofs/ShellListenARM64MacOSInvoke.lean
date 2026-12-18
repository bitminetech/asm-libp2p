import Proofs.ShellListenARM64MacOSReply
namespace Libp2p.ShellListen.ARM64.MacOS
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

theorem invokeListenOpt (e : Boundary b s q)
    (act : Active b s q fd 136 v) (domain : v.readReg64 (.gpr 22) = family .macos q)
    (next : State → Prop) (go : ∀ t, Active b s q fd 168 t → t.readReg64 (.gpr 22) = family .macos q → next t) :
    DoListenOpt b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,dom,mem,a0,a1,a2,a3,a4⟩ :=
    listenOptStep e (act.prep.safe e) act.step act.cur fd act.socket domain
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenOptMemOk
  have safe := prep.safe e
  have words := listenOptWords b s q v.mem
  refine ⟨u,path,⟨listenOptReady e safe ip live stk back,a0,a1,a2,a3,a4,?_,?_⟩,?_⟩
  · rw [mem]; exact words
  · exact safe.2.1 _ _ (e.scratch 200 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 168 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ ((keep.1 22 (by decide) (by decide)).trans dom)

theorem invokeV6 (e : Boundary b s q)
    (act : Active b s q fd 176 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 208 t → next t) :
    DoV6 b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3,a4⟩ :=
    v6Step e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork v6MemOk
  have safe := prep.safe e
  have words := v6Words b s q v.mem
  refine ⟨u,path,⟨v6Ready e safe ip live stk back,a0,a1,a2,a3,a4,?_,?_⟩,?_⟩
  · rw [mem]; exact words
  · exact safe.2.1 _ _ (e.scratch 200 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 208 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeBindSocket (e : Boundary b s q) (g : Grants s q)
    (act : Active b s q fd 224 v)
    (size : v.mem.read64 (desc s+128) = ShellSockaddr.resultLength q.address)
    (next : State → Prop) (go : ∀ t, Active b s q fd 240 t → next t) :
    DoBindSocket b s q fd v.mem v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2⟩ :=
    bindSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork bindSocketMemOk
  have safe := prep.safe e
  rw [size] at a2
  refine ⟨u,path,⟨bindSocketReady e safe ip live stk back,a0,a1,a2,?_,?_⟩,?_⟩
  · rw [mem]; exact payload s q v.mem b
  · exact safe.2.1 _ _ g.nativeRead
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 240 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeListenSocket (e : Boundary b s q)
    (act : Active b s q fd 248 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 260 t → next t) :
    DoListenSocket b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1⟩ :=
    listenSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨listenSocketReady e safe ip live stk back,a0,a1⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 260 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩

theorem invokeLocalName (e : Boundary b s q) (g : Grants s q)
    (act : Active b s q fd 268 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 292 t → (¬rejected (t.readReg64 .x0) → (sourceValue s t.mem).extent.toNat ≤ 128) → next t) :
    DoLocalName b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2⟩ :=
    localNameStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork localNameMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨localNameReady e safe ip live stk back,a0,a1,a2,?_,?_,?_,?_⟩,?_⟩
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

theorem invokeLastError (e : Boundary b s q)
    (act : Active b s q fd 352 v)
    (next : State → Prop) (go : ∀ t, Active b s q fd 356 t → t.readReg64 .x0 = q.errnoCell → next t) :
    DoLastError b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem⟩ :=
    lastErrorStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork lastErrorMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨lastErrorReady e safe ip live stk back⟩,?_⟩
  intro t reply tls
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 356 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ tls

theorem invokeCloseSocket (e : Boundary b s q) (g : Grants s q)
    (act : Active b s q fd 356 v) (ptr : v.readReg64 .x0 = q.errnoCell)
    (next : State → Prop) (go : ∀ t, Active b s q fd 368 t → t.readReg64 (.gpr 23) = (v.mem.read32 q.errnoCell).setWidth 64 → next t) :
    DoCloseSocket b s q fd ((v.mem.read32 q.errnoCell).setWidth 64) v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,err,mem,a0⟩ :=
    closeSocketStep e (act.prep.safe e) act.step act.cur fd act.socket ptr (act.prep.safe e |>.2.1 _ _ g.tls)
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork closeSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨closeSocketReady e safe ip live stk back,a0,err⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.sp = frame s := by
    rw [reply.stack,stk]
  have atRet : Arrived b s q 368 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,(keep.1 24 (by decide) (by decide)).trans len1⟩ ((keep.1 23 (by decide) (by decide)).trans err)

end Libp2p.ShellListen.ARM64.MacOS
