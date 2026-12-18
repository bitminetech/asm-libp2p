import Models.ShellBindRISCV64Network
import Proofs.ShellBindRISCV64OpenSocket
import Proofs.ShellBindRISCV64V6
import Proofs.ShellBindRISCV64RecvBuf
import Proofs.ShellBindRISCV64SendBuf
import Proofs.ShellBindRISCV64BindSocket
import Proofs.ShellBindRISCV64LocalName
import Proofs.ShellBindRISCV64CloseSocket
import Proofs.ShellBindRISCV64Held
namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {fd err : Word} {x : Machine} {tr : List Observation}

theorem invokeOpenSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : At p s base state stop 26 t) (dom : t.regs.get? .x10 = some (family .linux state.request))
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → At p s base state stop 32 v → v.regs.get? .x20 = some (family .linux state.request) → next res v) :
    DoOpenSocket p base state stop x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,familyReg,a10,a11,a12,a17,mem⟩ := doOpenSocket b a.live c.sp c.ctx c.input c.result dom
  have pc : u.regs.get? .PC = some (base+90) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ openSocketTrace base) u := seen _ _ (path _ _ (.done _ (.inr (.inl pc))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 31) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 31)⟩,a10,a11,a12,a17⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 32 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨live,⟨?_,?_,?_,?_⟩,prep⟩ ?_
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeV6 (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 36 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 45 v → next res v) :
    DoV6 p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a13,a14,a17,mem⟩ := doV6 b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+126) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ v6Trace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inl pc)))))
  have h := a.prep.scratchWrite b 200 (by decide) (by decide) (by decide) 1
  have prepared := h.congr mem
  have val : readAt p u (state.frame+200) = 1 := by
    have same := onStack b t 1 200 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 44) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 44)⟩,a10,a11,a12,a13,a14,a17,val⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 45 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeRecvBuf (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 45 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 54 v → next res v) :
    DoRecvBuf p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a13,a14,a17,mem⟩ := doRecvBuf b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+150) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ recvBufTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inl pc))))))
  have h := a.prep.scratchWrite b 200 (by decide) (by decide) (by decide) 4194304
  have prepared := h.congr mem
  have val : readAt p u (state.frame+200) = 4194304 := by
    have same := onStack b t 4194304 200 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 53) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 53)⟩,a10,a11,a12,a13,a14,a17,val⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 54 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeSendBuf (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 54 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 63 v → next res v) :
    DoSendBuf p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a13,a14,a17,mem⟩ := doSendBuf b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+174) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ sendBufTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inl pc)))))))
  have h := a.prep.scratchWrite b 200 (by decide) (by decide) (by decide) 4194304
  have prepared := h.congr mem
  have val : readAt p u (state.frame+200) = 4194304 := by
    have same := onStack b t 4194304 200 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 62) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 62)⟩,a10,a11,a12,a13,a14,a17,val⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 63 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeBindSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 67 t)
    (size : readAt p t (lengthPtr state) = ShellSockaddr.resultLength state.request.address)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 72 v → next res v) :
    DoBindSocket p base state stop fd t x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a17,mem⟩ := doBindSocket b a.live c.sp c.ctx c.input c.result a.token size
  have pc : u.regs.get? .PC = some (base+210) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ bindSocketTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inl pc))))))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 71) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 71)⟩,a10,a11,a12,a17,mem,links.scratch⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 72 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeLocalName (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 73 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 80 v →
      (¬res.toInt < 0 → (ShellAddress.RISCV64.value p v (source state) (lengthPtr state)).extent.toNat ≤ 128) → next res v) :
    DoLocalName p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a17,mem⟩ := doLocalName b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+242) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ localNameTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl pc)))))))))
  have h := a.prep.scratchWrite b 192 (by decide) (by decide) (by decide) 128
  have prepared := h.congr mem
  have val : readAt p u (lengthPtr state) = 128 := by
    have same := onStack b t 128 192 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 79) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 79)⟩,a10,a11,a12,a17,val,links.scratch⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 80 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩ (reply.size rfl)
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeCloseSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 96 t) (errCode : t.regs.get? .x10 = some err)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Live p s base v 100 → Prepared p s state stop v → v.regs.get? .x2 = some state.frame →
      v.regs.get? .x19 = some state.result → v.regs.get? .x21 = some (-err) → next res v) :
    DoCloseSocket p base state stop fd (-err) x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ptr,save,a10,a17,mem⟩ := doCloseSocket b a.live c.sp c.result a.token errCode
  have pc : u.regs.get? .PC = some (base+322) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ closeSocketTrace base) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl pc))))))))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 99) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 99)⟩,a10,a17,by simpa using save⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 100 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result live prep ?_ ?_ ?_
  have saveNeg : u.regs.get? .x21 = some (-err) := by simpa using save
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];first | assumption | simpa using save

end Libp2p.ShellBind.RISCV64
