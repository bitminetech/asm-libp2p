import Proofs.PeerReleaseX86_64Equal
import Proofs.PeerDownX86_64ReleaseJob
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem releaseTouches (x : Word) (h : covers (c.a.peer+4) 4 x ∨ covers c.a.child.cell c.a.q.release.span x) :
    c.a.cleaned x := by
  rcases h with ⟨i,hi,rfl⟩|row
  · apply Args.cleanWord (x:=c.a.peer) (.inl rfl)
    exact ⟨4 + i,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact .inr row

theorem releaseEnd {rights : PeerRelease.X86_64.Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : PeerRelease.X86_64.FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

theorem release (e : Boundary rights c s) (h : At c s t (c.base+289))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.regs.rdx = c.a.peer)
    (slots : Slots c s t.mem) (old : Original c.a (peek t.mem)) :
    ∃ m u, Segment rights c.base t (releaseJobEvents c) m ∧
      PeerRelease.X86_64.Boundary rights (c.base-61152) m c.a.q.release ∧ (ptr m = c.work ∧ arg m = c.a.child.cell ∧ m.regs.rdx = c.a.peer ∧ m.regs.rsp = c.frame-8) ∧
      PeerRelease.X86_64.Run rights (c.base-61152) m u c.a.q.release ∧
      At c s u (c.base+316) ∧ u.mxcsr = t.mxcsr ∧
      u.regs.rax = 0 ∧
      u.mem = PeerRelease.reference (fun n a v => n.writeSize .d a (v.setWidth 64)) poke c.a.child.cell c.a.peer c.a.q.release m.mem ∧ Slots c s u.mem ∧
      Stable c.stackBytes t.mem m.mem ∧ Stable c.a.cleaned m.mem u.mem ∧
      m.mem = (poke (poke t.mem (c.frame) (word c.a.q.release.count)) (c.frame-8) (c.base+316)) := by
  obtain ⟨m,pre,held,pc,sp,mem,flags,work,row,out⟩ := releaseJob e h state req peer old
  obtain ⟨d1,sl,count,linkWord⟩ := releaseJobFrame (u:=m) e slots mem
  have link : ret m = c.base+316 := by unfold ret;rw [sp];exact linkWord
  have entry := e.releaseEnvironment m (same held.stable) pc held.live sp link work row out
    e.geometry.release count
  obtain ⟨u,run,_,status,live,stack,keep,ready,memory⟩ := PeerRelease.X86_64.call entry
  change m.regs.rsi = _ at row
  have eq : u.mem = PeerRelease.reference (fun n a v => n.writeSize .d a (v.setWidth 64)) poke c.a.child.cell c.a.peer c.a.q.release m.mem := by
    unfold PeerRelease.X86_64.expected at memory
    rw [row,out] at memory;exact memory
  have d2 : Stable c.a.cleaned m.mem u.mem := by
    intro b hb
    apply ready.outside
    unfold PeerRelease.X86_64.touched
    rw [row,out]
    exact fun hit => hb (releaseTouches b hit)
  have stable := thenWrite held.stable (widen d2 cleanOwned)
  obtain ⟨bx,bp,r12,r13,r14,r15,_,fs,gs,xmm,mx,mm⟩ := keep
  refine ⟨m,u,pre,entry,⟨work,row,out,sp⟩,run,⟨?_,(releaseEnd run).trans link,?_⟩,
    mx.trans flags,status,eq,cleanSlots e d2 sl,d1,d2,mem⟩
  · apply move held live stable
    simp only [ScoreMeshLeave.X86_64.saved,bx,bp,r12,r13,r14,r15,fs,gs,xmm,mm]
  · rw [stack,sp];bv_omega


end Libp2p.PeerDown.X86_64
