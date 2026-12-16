import Proofs.StreamProposeARM64App
import Proofs.StreamProposeARM64Middle
namespace Libp2p.StreamPropose.ARM64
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
  Fixed s t ∧ t.pc = b+(if q.proposals = 0 then 68 else 96) ∧ ptr t = status q ∧ t.mem = result b s q ∧
  Stable (owned s q) s.mem t.mem ∧
  t.mem.read64 (frame s) = s.readReg64 .x29 ∧ t.mem.read64 (frame s+8) = s.readReg64 .lr



theorem gossipStable {q : StreamMsOut.Request} (e : StreamMsOut.ARM64.CallBoundary b t q) :
    Stable (StreamMsOut.ARM64.owned t q) t.mem (StreamMsOut.ARM64.result b t q) := by
  obtain ⟨x,_,fx,fp,hx⟩ := StreamMsOut.ARM64.first e
  obtain ⟨y,_,hy⟩ := StreamMsOut.ARM64.encoder e fx fp hx
  obtain ⟨z,_,fz,fpz,hz⟩ := StreamMsOut.ARM64.middle e hy
  obtain ⟨w,_,_,_,_,mem,st,_⟩ := StreamMsOut.ARM64.queue e fz fpz hz
  rw [←mem]
  exact st

theorem gossipSaved (b : Word) (s : State) (q : Request) (i : Nat) (hi : i ≤ 8) :
    (gsState b s q).mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  change (header b s q).read64 _ = _
  refine (readApart _ (frame s) i 32 (by omega) (by decide) _).trans ?_
  unfold encoded
  rw [BitVec.add_assoc (frame s) 40]
  refine (readApart _ (frame s) i 48 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 40 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 24 (by omega) (by decide) _).trans ?_
  exact readApart _ (frame s) i 16 (by omega) (by decide) _

theorem gossipResult (b : Word) (s t : State) (q : StreamMsOut.Request)
    (mem : s.mem = t.mem) (p : StreamMsOut.ARM64.ptr s = StreamMsOut.ARM64.ptr t)
    (sp : s.sp = t.sp) (fp : s.readReg64 .x29 = t.readReg64 .x29)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    StreamMsOut.ARM64.result b s q = StreamMsOut.ARM64.result b t q := by
  unfold StreamMsOut.ARM64.result StreamQueue.ARM64.result StreamQueue.ARM64.spill   StreamQueue.ARM64.pair
    StreamQueue.ARM64.saved StreamQueue.ARM64.frame
    StreamQueue.ARM64.ptr StreamQueue.ARM64.arg StreamQueue.ARM64.src
  unfold StreamMsOut.ARM64.queueState StreamMsOut.ARM64.prepared   StreamMsOut.ARM64.header StreamMsOut.ARM64.encoded
    StreamMsOut.ARM64.spill   StreamMsOut.ARM64.pair  StreamMsOut.ARM64.saved StreamMsOut.ARM64.frame
  unfold StreamMsOut.ARM64.ptr at p ⊢
  simp (config := {decide := true}) [HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.writeReg64,State.readReg64,
    RegFile.read,RegFile.write,Reg.x29,Reg.lr] at p fp lr ⊢
  simp only [sp,p,mem,fp,lr]

theorem gossipCall (e : CallBoundary b s q) (side : q.proposals = 0) (f : Fixed s t)
    (fp : t.readReg64 .x29 = frame s) (h : GossipArgs b s t q) :
    ∃ u, StreamMsOut.ARM64.Run (b+448) t u q.gossip ∧ Resume b s u q := by
  have entry := e.gossip side t h
  obtain ⟨u,run,⟨pc,ambientEq,regs⟩,val,mem,_⟩ := StreamMsOut.ARM64.verified entry
  have st := gossipStable entry
  rw [←mem] at st
  obtain ⟨_,_,sp,lr,x,y,z,m⟩ := h
  have live := congrArg (fun t => t.status) ambientEq
  have stack := congrArg (fun t => t.sp) ambientEq
  change HeapFree.ARM64.ptr t = _ at x
  change HeapFree.ARM64.arg t = _ at y
  have same : StreamMsOut.ARM64.owned t q.gossip = StreamMsOut.ARM64.owned (gsState 0 s q) q.gossip := by
    unfold StreamMsOut.ARM64.owned StreamMsOut.ARM64.localBytes StreamMsOut.ARM64.frame StreamMsOut.ARM64.ptr
    rw [x,sp]; rfl
  rw [same,m] at st
  have away (i : Nat) (hi : i ≤ 8) :
      u.mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
    refine (keep st ?_).trans (gossipSaved b s q i hi)
    intro j hj
    simpa only [word,StreamQueue.word,BitVec.ofNat_add,BitVec.add_assoc,if_pos side] using e.savedApart (i+j) (by omega)
  simp only [Resume,status,result,if_pos side]
  refine ⟨u,run,⟨live.trans f.1,stack.trans sp,ambientEq.trans f.2.2.1,?_⟩,pc.trans lr,val,?_,?_,?_,?_⟩
  · exact fun i hi a d => (regs i hi).trans (f.2.2.2 i hi a d)
  · rw [mem]
    exact gossipResult _ _ _ _ m x sp fp lr
  · have d : Stable (owned s q) (header b s q) u.mem := weaken st (fun _ h => .inr (by simpa only [if_pos side] using h))
    have l := widenLocal (q:=q) (headerStable b s q)
    exact ⟨fun a => (d.1 a).trans (l.1 a),fun a n r => d.2.1 _ _ (l.2.1 a n r),
      fun a n => (d.2.2.1 a n).trans (l.2.2.1 a n),fun a g => (d.2.2.2 a g).trans (l.2.2.2 a g)⟩
  · have g := away 0 (by decide)
    simp [word] at g
    exact g.trans (restore s).1
  · exact (away 8 (by decide)).trans (restore s).2

theorem appChildStable {q : StreamMsProto.Request} (e : StreamMsProto.ARM64.CallBoundary b t q) :
    Stable (StreamMsProto.ARM64.owned t q) t.mem (StreamMsProto.ARM64.result b t q) := by
  obtain ⟨x,_,fx,fp,hx⟩ := StreamMsProto.ARM64.first e
  obtain ⟨y,_,hy⟩ := StreamMsProto.ARM64.encoder e fx fp hx
  obtain ⟨z,_,fz,fpz,hz⟩ := StreamMsProto.ARM64.middle e hy
  obtain ⟨w,_,_,_,_,mem,st,_⟩ := StreamMsProto.ARM64.queue e fz fpz hz
  rw [←mem]
  exact st

theorem appSaved (b : Word) (s : State) (q : Request) (i : Nat) (hi : i ≤ 8) :
    (appState b s q).mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
  change (application s q).read64 _ = _
  refine (readApart _ (frame s) i 32 (by omega) (by decide) _).trans ?_
  refine (readApart _ (frame s) i 24 (by omega) (by decide) _).trans ?_
  exact readApart _ (frame s) i 16 (by omega) (by decide) _

theorem appResult (b : Word) (s t : State) (q : StreamMsProto.Request)
    (mem : s.mem = t.mem) (p : StreamMsProto.ARM64.ptr s = StreamMsProto.ARM64.ptr t)
    (sp : s.sp = t.sp) (fp : s.readReg64 .x29 = t.readReg64 .x29)
    (lr : s.readReg64 .lr = t.readReg64 .lr) :
    StreamMsProto.ARM64.result b s q = StreamMsProto.ARM64.result b t q := by
  unfold StreamMsProto.ARM64.result StreamQueue.ARM64.result StreamQueue.ARM64.spill   StreamQueue.ARM64.pair
    StreamQueue.ARM64.saved StreamQueue.ARM64.frame
    StreamQueue.ARM64.ptr StreamQueue.ARM64.arg StreamQueue.ARM64.src
  unfold StreamMsProto.ARM64.queueState StreamMsProto.ARM64.prepared   StreamMsProto.ARM64.header StreamMsProto.ARM64.encoded
    StreamMsProto.ARM64.spill   StreamMsProto.ARM64.pair  StreamMsProto.ARM64.saved StreamMsProto.ARM64.frame
  unfold StreamMsProto.ARM64.ptr at p ⊢
  simp (config := {decide := true}) [HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.writeReg64,State.readReg64,
    RegFile.read,RegFile.write,Reg.x29,Reg.lr] at p fp lr ⊢
  simp only [sp,p,mem,fp,lr]

theorem appCall (e : CallBoundary b s q) (side : q.proposals ≠ 0) (f : Fixed s t)
    (fp : t.readReg64 .x29 = frame s) (h : AppArgs b s t q) :
    ∃ u, StreamMsProto.ARM64.Run (b+528) t u q.app ∧ Resume b s u q := by
  have entry := e.app side t h
  obtain ⟨u,run,⟨pc,ambientEq,regs⟩,val,mem,_⟩ := StreamMsProto.ARM64.verified entry
  have st := appChildStable entry
  rw [←mem] at st
  obtain ⟨_,_,sp,lr,x,y,m⟩ := h
  have live := congrArg (fun t => t.status) ambientEq
  have stack := congrArg (fun t => t.sp) ambientEq
  change HeapFree.ARM64.ptr t = _ at x
  change HeapFree.ARM64.arg t = _ at y
  have same : StreamMsProto.ARM64.owned t q.app = StreamMsProto.ARM64.owned (appState 0 s q) q.app := by
    unfold StreamMsProto.ARM64.owned StreamMsProto.ARM64.localBytes StreamMsProto.ARM64.frame StreamMsProto.ARM64.ptr
    rw [x,sp]; rfl
  rw [same,m] at st
  have away (i : Nat) (hi : i ≤ 8) :
      u.mem.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
    refine (keep st ?_).trans (appSaved b s q i hi)
    intro j hj
    simpa only [word,StreamQueue.word,BitVec.ofNat_add,BitVec.add_assoc,if_neg side] using e.savedApart (i+j) (by omega)
  simp only [Resume,status,result,if_neg side]
  refine ⟨u,run,⟨live.trans f.1,stack.trans sp,ambientEq.trans f.2.2.1,?_⟩,pc.trans lr,val,?_,?_,?_,?_⟩
  · exact fun i hi a d => (regs i hi).trans (f.2.2.2 i hi a d)
  · rw [mem]
    exact appResult _ _ _ _ m x sp fp lr
  · have d : Stable (owned s q) (application s q) u.mem := weaken st (fun _ h => .inr (by simpa only [if_neg side] using h))
    have l := widenLocal (q:=q) (appStable s q)
    exact ⟨fun a => (d.1 a).trans (l.1 a),fun a n r => d.2.1 _ _ (l.2.1 a n r),
      fun a n => (d.2.2.1 a n).trans (l.2.2.1 a n),fun a g => (d.2.2.2 a g).trans (l.2.2.2 a g)⟩
  · have g := away 0 (by decide)
    simp [word] at g
    exact g.trans (restore s).1
  · exact (away 8 (by decide)).trans (restore s).2

end Libp2p.StreamPropose.ARM64
