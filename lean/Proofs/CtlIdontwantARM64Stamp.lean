import Proofs.CtlIdontwantARM64Flow
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


open SeenFind (AtByte)
variable {left head : Word} {o : Response}

theorem stamp {h0 : Word} (bound : h0 < q.slots) (e : CallBoundary b s q)
    (h : Copying b s t q m 444 o.next o.value o.length (entry (ring s) h0))
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q stampPath 0 (entry (ring s) h0)) u ∧ Copying b s u q (write (write m (entry (ring s) h0) q.heartbeat) ((entry (ring s) h0)+8) o.length) 460 o.next o.value o.length ((entry (ring s) h0)+16) := by
  apply runPhase (xs:=stampPath)
  obtain ⟨⟨last,⟨live,src,io⟩,pc,idx,value,len,mem,kept⟩,dst0⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s+40) = q.heartbeat := z.clock
  have rdOk : m.canRead (arg s+40) 8 = true := z.safe.2.1 _ _ (e.headerR 5 (by decide))
  have z1 := z.record (laws e) bound (.inl rfl) q.heartbeat
  have z2 := z1.record (laws e) bound (.inr rfl) o.length
  have im1 : HasImage b (write m (entry (ring s) h0) q.heartbeat) := loaded e (z1).safe
  have im2 : HasImage b (write (write m (entry (ring s) h0) q.heartbeat) ((entry (ring s) h0)+8) o.length) := loaded e (z2).safe
  have wr1 : m.canWrite (entry (ring s) h0) 8 = true := (z.safe.2.2.1 _ _).trans (e.slotTime _ bound)
  have wr2 : (write m (entry (ring s) h0) q.heartbeat).canWrite ((entry (ring s) h0)+8) 8 = true :=
    (z1.safe.2.2.1 _ _).trans (e.slotSize _ bound)
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at rd rdOk im1 im2 wr1 wr2 last live src io pc idx value len mem dst0 amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,stampPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,im1,im2,wr1,wr2,last,live,src,io,pc,idx,value,len,mem,dst0,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)


end Libp2p.CtlIdontwant.ARM64
