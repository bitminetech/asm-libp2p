import Proofs.YamuxStreamX86_64Ack
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem zeroRef (v : Valid q) (empty : StreamNew.slot q.stream = 0) :
    StreamNew.reference write (ptr s) (out s) q.stream s.mem = write s.mem (out s) 0 := by
  have no := (StreamNew.empty v.stream).mp empty
  unfold StreamNew.selection StreamNew.word at no
  rw [StreamNew.reference,if_pos empty,AllocSlot.reference,no]


theorem wroteShort {p v : Word} (st : Stable (Rest s q) (saved s) m)
    (fit : ∀ y, Region p 4 y → Rest s q y) :
    Stable (Rest s q) (saved s) (m.writeSize .d p v) := by
  intro y hy
  exact (VarintLength.X86_64.writeN_outside m p y v 4
    (fun j hj eq => hy (fit y ⟨j,hj,eq⟩))).trans (st y hy)

theorem queueStage (e : Boundary r b s q) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (enqueue write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) q m) := by
  have ownedQ (y : Word) (hy : Region (ptr s+conn q+1632) 32 y) : Rest s q y :=
    .inr (.inr (.inr (.inl (ownerSub e.valid 1632 32 (by decide) hy))))
  unfold enqueue
  split
  next yes =>
    apply wrote _ (fun y d => ownedQ y (sub 0 (by decide : 0+8 ≤ 32) (by simpa [word] using d)))
    have fit : MuxRst.slotOffset q.resets+4 ≤ 32 := (MuxRst.slot_fits yes).2
    exact wroteShort st (fun y d => ownedQ y (sub _ fit d))
  · exact st

theorem runReset (e : Boundary r b s q) (syn : q.side = 0) (miss : lookup q q.side = 0)
    (valid : peerID q = true) (inMem : ResetInput b s q m)
    (st : Stable (Rest s q) (saved s) m) (h : Held s u)
    (k : AtCall s u (b-896) (b+275) (ptr s+conn q+1632) (frame s+32) (resetting b s m))
    (same : Same s m (write s.mem (out s) 0)) :
    ∃ v, Piece r b s q u v .reset ∧ Live s v (b+275) ∧
      Stable (Rest s q) (saved s) v.mem ∧
      Same s v.mem (enqueue write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) q (write s.mem (out s) 0)) := by
  have call := e.resetEntry syn miss valid m inMem u k
  obtain ⟨v,run,_,pc,sp,ms,mem,env,_,regs⟩ := MuxRst.X86_64.executes _ _ _ _ call
  have live : Live s v (b+275) := by
    refine ⟨pc.trans k.ret,ms,?_,?_⟩
    · rw [sp,k.sp,link]; bv_omega
    · simp only [VarintLength.X86_64.ambient,Prod.mk.injEq] at env
      have a := regs .rbx (by simp)
      have c := regs .rbp (by simp)
      have f := regs .r12 (by simp)
      have g := regs .r13 (by simp)
      have i := regs .r14 (by simp)
      have j := regs .r15 (by simp)
      simp only [Regs.get] at a c f g i j
      simp only [Kept,a,c,f,g,i,j,env.1,env.2.1,env.2.2.1,env.2.2.2.1,env.2.2.2.2]
      exact h
  have before : Stable (Rest s q) (saved s) (resetting b s m) := linkedRest st _
  have eq : Same s (resetting b s m) (write s.mem (out s) 0) := by
    have g : Stable (scratch s) m (resetting b s m) :=
      wrote (self _ _) (fun _ d => .inr (.inl d))
    exact fun y hy => (g _ hy).trans (same y hy)
  have pk := k.state
  unfold ptr at pk
  have final : v.mem = enqueue write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) q (resetting b s m) := by
    rw [mem]
    simp only [MuxRst.X86_64.referenceMemory,MuxRst.X86_64.slotAddr,MuxRst.X86_64.stateAddr,
      pk,k.mem,enqueue,ptr,write,word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  refine ⟨v,⟨k.state,k.input,k.sp,call,run⟩,live,?_,?_⟩
  · rw [final]; exact queueStage e before
  · rw [final]; exact eq.queue _ _

end Libp2p.YamuxStream.X86_64
