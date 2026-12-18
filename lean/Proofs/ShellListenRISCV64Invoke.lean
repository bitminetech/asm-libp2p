import Models.ShellListenRISCV64Network
import Proofs.ShellListenRISCV64OpenSocket
import Proofs.ShellListenRISCV64ListenOpt
import Proofs.ShellListenRISCV64V6
import Proofs.ShellListenRISCV64BindSocket
import Proofs.ShellListenRISCV64ListenSocket
import Proofs.ShellListenRISCV64LocalName
import Proofs.ShellListenRISCV64CloseSocket
import Proofs.ShellListenRISCV64Held
namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

variable {fd err : Word} {x : Machine} {tr : List Observation}

theorem invokeOpenSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : At p s base state stop 25 t) (dom : t.regs.get? .x10 = some (family .linux state.request))
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → At p s base state stop 31 v → v.regs.get? .x20 = some (family .linux state.request) → next res v) :
    DoOpenSocket p base state stop x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,familyReg,a10,a11,a12,a17,mem⟩ := doOpenSocket b a.live c.sp c.ctx c.input c.result dom
  have pc : u.regs.get? .PC = some (base+86) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ openSocketTrace base) u := seen _ _ (path _ _ (.done _ (.inr (.inl pc))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 30) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 30)⟩,a10,a11,a12,a17⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 31 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨live,⟨?_,?_,?_,?_⟩,prep⟩ ?_
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeListenOpt (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 33 t) (dom : t.regs.get? .x20 = some (family .linux state.request))
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 42 v → v.regs.get? .x20 = some (family .linux state.request) → next res v) :
    DoListenOpt p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,familyReg,a10,a11,a12,a13,a14,a17,mem⟩ := doListenOpt b a.live c.sp c.ctx c.input c.result a.token dom
  have pc : u.regs.get? .PC = some (base+114) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ listenOptTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inl pc)))))
  have h := a.prep.scratchWrite b 200 (by decide) (by decide) (by decide) 1
  have prepared := h.congr mem
  have val : readAt p u (state.frame+200) = 1 := by
    have same := onStack b t 1 200 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 41) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 41)⟩,a10,a11,a12,a13,a14,a17,val⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 42 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩ ?_
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeV6 (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 44 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 53 v → next res v) :
    DoV6 p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a13,a14,a17,mem⟩ := doV6 b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+144) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ v6Trace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inl pc))))))
  have h := a.prep.scratchWrite b 200 (by decide) (by decide) (by decide) 1
  have prepared := h.congr mem
  have val : readAt p u (state.frame+200) = 1 := by
    have same := onStack b t 1 200 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 52) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 52)⟩,a10,a11,a12,a13,a14,a17,val⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 53 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeBindSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 57 t)
    (size : readAt p t (lengthPtr state) = ShellSockaddr.resultLength state.request.address)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 62 v → next res v) :
    DoBindSocket p base state stop fd t x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a17,mem⟩ := doBindSocket b a.live c.sp c.ctx c.input c.result a.token size
  have pc : u.regs.get? .PC = some (base+180) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ bindSocketTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inl pc)))))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 61) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 61)⟩,a10,a11,a12,a17,mem,links.scratch⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 62 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeListenSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 63 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 67 v → next res v) :
    DoListenSocket p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a17,mem⟩ := doListenSocket b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+200) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ listenSocketTrace base) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inl pc))))))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 66) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 66)⟩,a10,a11,a17⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 67 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeLocalName (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 68 t)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Active p s base state stop fd 75 v →
      (¬res.toInt < 0 → (ShellAddress.RISCV64.value p v (source state) (lengthPtr state)).extent.toNat ≤ 128) → next res v) :
    DoLocalName p base state stop fd x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ctx,inp,ptr,tok,a10,a11,a12,a17,mem⟩ := doLocalName b a.live c.sp c.ctx c.input c.result a.token
  have pc : u.regs.get? .PC = some (base+232) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ localNameTrace base state) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl pc)))))))))
  have h := a.prep.scratchWrite b 192 (by decide) (by decide) (by decide) 128
  have prepared := h.congr mem
  have val : readAt p u (lengthPtr state) = 128 := by
    have same := onStack b t 128 192 (by decide) (by decide)
    simpa only [readAt,lengthPtr,Placement.view,mem] using same
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 74) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 74)⟩,a10,a11,a12,a17,val,links.scratch⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 75 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result ⟨⟨live,⟨?_,?_,?_,?_⟩,prep⟩,?_⟩ (reply.size rfl)
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];assumption

theorem invokeCloseSocket (b : Boundary p s base state stop) (links : Linked p s base state)
    (a : Active p s base state stop fd 90 t) (errCode : t.regs.get? .x10 = some err)
    (seen : Prefix p base stop state x tr t) (next : Next)
    (go : ∀ res v, v.regs.get? .x10 = some res → Live p s base v 94 → Prepared p s state stop v → v.regs.get? .x2 = some state.frame →
      v.regs.get? .x19 = some state.result → v.regs.get? .x21 = some (-err) → next res v) :
    DoCloseSocket p base state stop fd (-err) x tr next := by
  have c := a.cursor
  obtain ⟨u,path,l,sp,ptr,save,a10,a17,mem⟩ := doCloseSocket b a.live c.sp c.result a.token errCode
  have pc : u.regs.get? .PC = some (base+308) := l.pc
  have run : ClosedExecution base stop (PeerSafe p base state stop) x
      (tr ++ closeSocketTrace base) u := seen _ _ (path _ _ (.done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl pc))))))))))
  have prepared := a.prep.congr mem
  refine ⟨u,segment run,⟨⟨l.pc,⟨sp,stackAligned b⟩,fetch_for_boundary b l.stable l.image (siteAt_mem 93) l.pc,
    decoded_with_extensions u (b.profile u l.stable).1 (b.profile u l.stable).2 (siteAt_mem 93)⟩,a10,a17,by simpa using save⟩,?_⟩
  intro res v reply
  have prep := prepared.resume b reply
  have live : Live p s base v 94 := ⟨l.stable.trans reply.stable,prep.held.code links b,by rw [reply.pc,sequentialTarget,sitePC,BitVec.add_assoc];rfl⟩
  refine go res v reply.result live prep ?_ ?_ ?_
  have saveNeg : u.regs.get? .x21 = some (-err) := by simpa using save
  all_goals rw [reply.keep _ (by decide) (by decide) (by decide)];first | assumption | simpa using save

end Libp2p.ShellListen.RISCV64
