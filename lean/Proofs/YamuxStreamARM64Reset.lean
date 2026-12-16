import Proofs.YamuxStreamARM64Ack
namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem zeroRef (v : Valid q) (empty : StreamNew.slot q.stream = 0) :
    StreamNew.reference Memory.write64 (ptr s) (out s) q.stream s.mem = Memory.write64 s.mem (out s) 0 := by
  have no := (StreamNew.empty v.stream).mp empty
  unfold StreamNew.selection StreamNew.word at no
  rw [StreamNew.reference,if_pos empty,AllocSlot.reference,no]


theorem wroteShort {p : Word} {v : BitVec 32} (st : Stable (Rest s q) (saved s) m)
    (fit : ∀ y, Contains p 4 y → Rest s q y) :
    Stable (Rest s q) (saved s) (m.write32 p v) := by
  refine ⟨fun y => by simp only [Memory.write32,write8_perm,st.1],?_,?_,?_⟩
  · intro y k h
    unfold Memory.write32
    repeat apply PeerEvict.ARM64.writeByteReadable
    exact st.2.1 y k h
  · intro y k
    exact Eq.trans (show (m.write32 p v).canWrite y k = m.canWrite y k by
      simp only [Memory.canWrite,Memory.write32,write8_allPerm]) (st.2.2.1 y k)
  · intro y hy
    exact (MuxRst.ARM64.write32_outside _ _ _ _ (fun j eq => hy (fit y ⟨j,eq⟩))).trans (st.2.2.2 y hy)

theorem queueStage (e : CallBoundary b s q) (st : Stable (Rest s q) (saved s) m) :
    Stable (Rest s q) (saved s) (enqueue Memory.write64 Memory.write32 (ptr s) q m) := by
  have ownedQ (y : Word) (hy : Contains (ptr s+conn q+1632) 32 y) : Rest s q y :=
    .inr (.inr (.inl (ownerSub e.valid 1632 32 (by decide) hy)))
  unfold enqueue
  split
  next yes =>
    apply Stable.word _ (fun y d => ownedQ y (subrange 0 (by decide : 0+8 ≤ 32) (by simpa [word] using d)))
    have fit : MuxRst.slotOffset q.resets+4 ≤ 32 := (MuxRst.slot_fits yes).2
    exact wroteShort st (fun y d => ownedQ y (subrange _ fit d))
  · exact st

theorem runReset (e : CallBoundary b s q) (syn : q.side = 0) (miss : lookup q q.side = 0)
    (valid : peerID q = true) (inMem : ResetInput b s q m)
    (st : Stable (Rest s q) (saved s) m) (h : Held s u)
    (k : AtCall s u (b-912) (b+232) (ptr s+conn q+1632) (frame s+48) (resetting m))
    (same : Same s m (Memory.write64 s.mem (out s) 0)) :
    ∃ v, Piece b s q u v .reset ∧ Live s v (b+232) ∧
      Stable (Rest s q) (saved s) v.mem ∧
      Same s v.mem (enqueue Memory.write64 Memory.write32 (ptr s) q (Memory.write64 s.mem (out s) 0)) := by
  have call := e.resetEntry syn miss valid m inMem u k
  obtain ⟨v,run,_,pc,sp,ms,_,mem,env,regs⟩ := MuxRst.ARM64.executes _ _ _ _ call
  have live : Live s v (b+232) := by
    refine ⟨pc.trans k.ret,ms.trans k.running,sp.trans k.sp,
      (regs 29 (by decide)).trans h.1,env.trans h.2.1,?_⟩
    intro j hj ha hb hc
    exact (regs j (by simp; bv_omega)).trans (h.2.2 j hj ha hb hc)
  have before : Stable (Rest s q) (saved s) (resetting m) := st
  have eq : Same s (resetting m) (s.mem.write64 (out s) 0) := same
  have pk := k.state
  unfold ptr HeapFree.ARM64.ptr at pk
  have final : v.mem = enqueue Memory.write64 Memory.write32 (ptr s) q (resetting m) := by
    rw [mem]
    simp only [MuxRst.ARM64.referenceMemory,MuxRst.ARM64.slotAddr,MuxRst.ARM64.stateAddr,
      pk,k.mem,enqueue,ptr,HeapFree.ARM64.ptr,word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  refine ⟨v,⟨k.state,k.input,k.sp,call,run⟩,live,?_,?_⟩
  · rw [final]; exact queueStage e before
  · rw [final]; exact eq.queue _ _

end Libp2p.YamuxStream.ARM64
