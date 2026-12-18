import Proofs.QResetX86_64Equal
import Proofs.HeapAllocX86_64Memory
import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64PathReject
namespace Libp2p.QOpened.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

local instance resetPlace : QReset.X86_64.Placement := qResetPlacement

theorem callReject (e : Boundary r b s q) (ok : rejects q) (d : Live s t (b+336))
    (m : t.mem = pending b s q) (st : Stable (Rest s q) (spilled s) (pending b s q)) (events : read (pending b s q) (ptr s+1504) = word q.events) :
    ∃ u w, Part r b s q rejectPath t u ∧ Piece r b s q u w .reject ∧ Live s w (b+361) ∧
      w.mem = resetStream b s q (pending b s q) (reset q) ∧ Stable (Rest s q) (spilled s) w.mem := by
  obtain ⟨u,part,pc,running,sp,held,memory,p0,p1⟩ := stepReject e d m st events
  have back : ret u = (b+361) := by
    unfold ret
    rw [sp,memory]
    exact stored _ _ _
  have args : rejectArgs b s u q := ⟨pc,running,sp,back,p0,p1,memory,held.2.2.2.2.2.2.2.2.2.1⟩
  have en := e.rejectEntry ok u args
  obtain ⟨w,run,_,mem,site,top,status,env,_,kept⟩ := QReset.X86_64.execute en
  have live : Live s w (b+361) := by
    refine ⟨site.trans back,status,top.trans ?_,keepChain held ?_⟩
    · rw [sp]; unfold link; bv_omega
    simp only [VarintLength.X86_64.ambient, Prod.mk.injEq] at env
    exact ⟨kept .rbx (by simp [QReset.X86_64.Clobbered]),kept .rbp (by simp [QReset.X86_64.Clobbered]),kept .r12 (by simp [QReset.X86_64.Clobbered]),kept .r13 (by simp [QReset.X86_64.Clobbered]),kept .r14 (by simp [QReset.X86_64.Clobbered]),kept .r15 (by simp [QReset.X86_64.Clobbered]),env⟩
  refine ⟨u,w,part,⟨args,en,run⟩,live,?_,?_⟩
  · rw [mem]
    let v := invoke s (b+361) (ptr s+word q.events) (frame s+56) (0) (pending b s q)
    have memory' : u.mem = v.mem := memory
    have p : u.regs.rdi = v.regs.rdi := p0
    have sp' : u.regs.rsp = v.regs.rsp := sp
    change QReset.X86_64.finalMemory (b-1984) u (reset q) = QReset.X86_64.finalMemory (b-1984) v (reset q)
    simp only [QReset.X86_64.finalMemory,QReset.X86_64.queue,QReset.X86_64.stackWrites,QReset.X86_64.slot,QReset.X86_64.stack,memory',p,sp']
  · have space := e.rejectSpace ok u args
    have delta : Stable (Rest s q) u.mem (QReset.X86_64.finalMemory (b-1984) u (reset q)) := by
      intro x hx
      have deny : ¬(edits s q x ∨ Region (link s) 8 x) := by
        rintro (h|h)
        · exact hx (.inr (.inr h))
        · exact hx (.inr (.inl h))
      exact QReset.X86_64.frame_memory _ _ _ _ (fun a => deny (space x (.inl a)))
        (fun a => deny (space x (.inr a)))
    rw [mem]
    rw [memory] at delta
    exact chain (linkRest (st) (b+361)) delta

end Libp2p.QOpened.X86_64
