import Proofs.StreamMsProtoARM64Middle
namespace Libp2p.StreamMsProto.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}
open StreamQueue (Bytes Clear)
open StreamQueue.ARM64 (self weaken keep wordStable byteStable)

def Resume (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+76 ∧ ptr t = status q ∧ t.mem = result b s q ∧
  Stable (owned s q) s.mem t.mem ∧
  t.mem.read64 (frame s) = s.readReg64 .x29 ∧ t.mem.read64 (frame s+8) = s.readReg64 .lr


theorem queueStable {q : StreamQueue.Request} (e : StreamQueue.ARM64.CallBoundary b t q) :
    Stable (StreamQueue.ARM64.owned t q) t.mem (StreamQueue.ARM64.result b t q) := by
  suffices ∃ u, StreamQueue.ARM64.Resume b t u q by
    obtain ⟨u,_,_,_,mem,st,_⟩ := this
    rw [←mem]; exact st
  by_cases h : q.count = 0
  · obtain ⟨u,_,out⟩ := StreamQueue.ARM64.empty e h
    exact ⟨u,out⟩
  obtain ⟨_,_,hx⟩ := StreamQueue.ARM64.first e h
  obtain ⟨_,_,hy⟩ := StreamQueue.ARM64.alloc e h hx
  obtain ⟨u,_,out⟩ := StreamQueue.ARM64.middle e h hy
  exact ⟨u,out⟩

theorem restorePacked (s : State) (v : Valid q) (i : Nat) (hi : i ≤ 8) :
    (prepared s q).read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  refine (readApart _ (frame s) i 48 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 40 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 32 (by omega) (by decide) _).trans ?_
  refine (encKept s v i (by omega)).trans ?_
  refine (readApart _ (frame s) i 40 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 32 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 24 (by omega) (by decide) _).trans ?_
  exact readApart _ (frame s) i 16 (by omega) (by decide) _

theorem queue (e : CallBoundary b s q) (f : Fixed s t) (fp : t.readReg64 .x29 = frame s)
    (h : QueueArgs b s t q) :
    ∃ u, StreamQueue.ARM64.Run (b+67936) t u q.queue ∧ Resume b s u q := by
  have entry := e.queue t h
  obtain ⟨u,run,⟨pc,ambientEq,regs⟩,val,mem,_⟩ := StreamQueue.ARM64.verified entry
  have st := queueStable entry
  rw [←mem] at st
  obtain ⟨_,_,sp,lr,x,y,z,m,_⟩ := h
  have live := congrArg (fun t => t.status) ambientEq
  have stack := congrArg (fun t => t.sp) ambientEq
  change HeapFree.ARM64.ptr t = _ at x
  change HeapFree.ARM64.arg t = _ at y
  change t.readReg64 .x2 = _ at z
  have same : StreamQueue.ARM64.owned t q.queue =
      StreamQueue.ARM64.owned (queueState b s q) q.queue := by
    unfold StreamQueue.ARM64.owned StreamQueue.ARM64.localBytes StreamQueue.ARM64.frame
    unfold StreamQueue.ARM64.ptr StreamQueue.ARM64.arg
    rw [x,y,sp]; rfl
  rw [same,m] at st
  have away (i : Nat) (hi : i ≤ 8) :
      u.mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
    refine (keep st ?_).trans (restorePacked s e.valid i hi)
    intro j hj
    simpa only [word,StreamQueue.word,BitVec.ofNat_add,BitVec.add_assoc] using e.savedApart (i+j) (by omega)
  refine ⟨u,run,⟨live.trans f.1,stack.trans sp,ambientEq.trans f.2.2.1,?_⟩,pc.trans lr,val,?_,?_,?_,?_⟩
  · exact fun i hi a d => (regs i hi).trans (f.2.2.2 i hi a d)
  · rw [mem,result]
    unfold StreamQueue.ARM64.result StreamQueue.ARM64.spill StreamQueue.ARM64.pair
      StreamQueue.ARM64.saved StreamQueue.ARM64.frame StreamQueue.ARM64.ptr
      StreamQueue.ARM64.arg StreamQueue.ARM64.src
    rw [sp,fp,lr,x,y,z,m]; rfl
  · have d : Stable (owned s q) (prepared s q) u.mem := weaken st (fun _ h => .inr h)
    have l := widenLocal (q:=q) (packedStable s e.valid)
    exact ⟨fun a => (d.1 a).trans (l.1 a),fun a n r => d.2.1 _ _ (l.2.1 a n r),
      fun a n => (d.2.2.1 a n).trans (l.2.2.1 a n),fun a g => (d.2.2.2 a g).trans (l.2.2.2 a g)⟩
  · have g := away 0 (by decide)
    simp [word] at g
    exact g.trans (restore s).1
  · exact (away 8 (by decide)).trans (restore s).2

end Libp2p.StreamMsProto.ARM64
