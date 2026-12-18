import Proofs.ShellListenX86_64WindowsReply
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

variable {fd : Word}

theorem invokeListenOpt (e : Boundary r b s q)
    (act : Active b s q fd 117 v) (domain : v.regs.r13 = family .windows q)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 165 t → t.regs.r13 = family .windows q → next t) :
    DoListenOpt r b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,dom,mem,a0,a1,a2,a3⟩ :=
    listenOptStep e (act.prep.safe e) act.step act.cur fd act.socket domain
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenOptMemOk
  have safe := prep.safe e
  have words := listenOptWords b s q v.mem
  refine ⟨u,path,⟨listenOptReady e safe ip live stk back,a0,a1,a2,a3,?_,?_,?_,?_⟩,?_⟩
  · rw [mem]; exact words.1
  · exact (e.scratch 200 (by decide)).1

  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc],mem]
    exact words.2
  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    exact (e.scratch 32 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 165 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩ (keep.2.2.2.1.trans dom)

theorem invokeV6 (e : Boundary r b s q)
    (act : Active b s q fd 171 v)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 219 t → next t) :
    DoV6 r b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2,a3⟩ :=
    v6Step e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork v6MemOk
  have safe := prep.safe e
  have words := v6Words b s q v.mem
  refine ⟨u,path,⟨v6Ready e safe ip live stk back,a0,a1,a2,a3,?_,?_,?_,?_⟩,?_⟩
  · rw [mem]; exact words.1
  · exact (e.scratch 200 (by decide)).1

  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc],mem]
    exact words.2
  · rw [stk,show link s+40=frame s+32 by simp [link,BitVec.sub_eq_add_neg,BitVec.add_assoc]]
    exact (e.scratch 32 (by decide)).1
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 219 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩

theorem invokeBindSocket (e : Boundary r b s q) (g : Grants r s q)
    (act : Active b s q fd 240 v)
    (size : v.mem.readSize .q (desc s+128) = ShellSockaddr.resultLength q.address)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 261 t → next t) :
    DoBindSocket r b s q fd v.mem v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2⟩ :=
    bindSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork bindSocketMemOk
  have safe := prep.safe e
  rw [size] at a2
  refine ⟨u,path,⟨bindSocketReady e safe ip live stk back,a0,a1,a2,?_,?_⟩,?_⟩
  · rw [mem]; exact payload s q v.mem b
  · exact g.nativeRead
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 261 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩

theorem invokeListenSocket (e : Boundary r b s q)
    (act : Active b s q fd 265 v)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 278 t → next t) :
    DoListenSocket r b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1⟩ :=
    listenSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork listenSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨listenSocketReady e safe ip live stk back,a0,a1⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 278 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩

theorem invokeLocalName (e : Boundary r b s q) (g : Grants r s q)
    (act : Active b s q fd 282 v)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 315 t → (¬rejected (t.regs.rax) → (sourceValue s t.mem).extent.toNat ≤ 128) → next t) :
    DoLocalName r b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem,a0,a1,a2⟩ :=
    localNameStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork localNameMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨localNameReady e safe ip live stk back,a0,a1,a2,?_,?_,?_,?_⟩,?_⟩
  · rw [mem,desc,BitVec.add_assoc]; exact localNameWords b s q v.mem
  · exact g.nativeWrite
  · exact g.capacityRead
  · exact g.capacityWrite
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 315 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩ (reply.length rfl)

theorem invokeLastError (e : Boundary r b s q)
    (act : Active b s q fd 369 v)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 374 t → next t) :
    DoLastError r b s q fd v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,mem⟩ :=
    lastErrorStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork lastErrorMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨lastErrorReady e safe ip live stk back⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 374 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩

theorem invokeCloseSocket (e : Boundary r b s q)
    (act : Active b s q fd 374 v)
    (next : Cpu → Prop) (go : ∀ t, Active b s q fd 385 t → t.regs.r15 = v.regs.rax &&& 4294967295#64 → next t) :
    DoCloseSocket r b s q fd (v.regs.rax &&& 4294967295#64) v next := by
  obtain ⟨u,path,ip,live,held,stk,back,c1,len1,err,mem,a0⟩ :=
    closeSocketStep e (act.prep.safe e) act.step act.cur fd act.socket
  have prep : Prepared s q u.mem := by rw [mem];exact act.prep.localWork closeSocketMemOk
  have safe := prep.safe e
  refine ⟨u,path,⟨closeSocketReady e safe ip live stk back,a0,err⟩,?_⟩
  intro t reply
  have keep := reply.keep
  have sp : t.regs.rsp = frame s := by
    rw [reply.stack,stk,link,BitVec.sub_add_cancel]
  have atRet : Arrived b s q 385 t :=
    ⟨⟨reply.resume.trans back,reply.live,sp,held.combine keep,rfl⟩,c1.keep keep,afterReply prep reply stk⟩
  exact go t ⟨atRet,keep.2.2.2.2.1.trans len1⟩ (keep.2.2.2.2.2.1.trans err)

end Libp2p.ShellListen.X86_64.Windows
