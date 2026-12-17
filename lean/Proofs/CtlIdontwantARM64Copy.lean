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

theorem copyMore {cur x len dst : Word} (bound : x.toNat < q.input.length)
    (inside : ByteTarget (storage s q) q dst) (cond : len-1 ≠ 0) (e : CallBoundary b s q)
    (h : Copying b s t q m 460 cur x len dst)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q copyPath x dst) u ∧ Copying b s u q (putByte m dst (byteAt q x.toNat)) 460 cur (x+1) (len-1) (dst+1) := by
  apply runPhase (xs:=copyPath)
  obtain ⟨⟨last,⟨live,src,io⟩,pc,idx,value,len0,mem,kept⟩,dst0⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rd
  have rdOk := e.body x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rdOk
  obtain ⟨h0,hh,k,hk,atDst⟩ := inside
  have wr := e.slotData h0 hh k hk
  change dst = entry (ring s) h0+16+word k at atDst
  rw [← atDst] at wr
  have inside : ByteTarget (storage s q) q dst := ⟨h0,hh,k,hk,atDst⟩
  have rdOk := z.safe.2.1 _ _ rdOk
  have wr := (z.safe.2.2.1 _ _).trans wr
  have updated : HasImage b (putByte m dst (byteAt q x.toNat)) := loaded e (z.push (laws e) inside (byteAt q x.toNat)).safe
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at rd rdOk wr updated cond last live src io pc idx value len0 mem dst0 amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      putByte,phase,copyPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,wr,updated,cond,last,live,src,io,pc,idx,value,len0,mem,dst0,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem copyLast {cur x len dst : Word} (bound : x.toNat < q.input.length)
    (inside : ByteTarget (storage s q) q dst) (cond : len-1 = 0) (e : CallBoundary b s q)
    (h : Copying b s t q m 460 cur x len dst)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q copyPath x dst) u ∧ Waiting b s u q (putByte m dst (byteAt q x.toNat)) 488 cur := by
  apply runPhase (xs:=copyPath)
  obtain ⟨⟨last,⟨live,src,io⟩,pc,idx,value,len0,mem,kept⟩,dst0⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd := currentData e z x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rd
  have rdOk := e.body x.toNat bound
  rw [show word x.toNat = x by simp [word]] at rdOk
  obtain ⟨h0,hh,k,hk,atDst⟩ := inside
  have wr := e.slotData h0 hh k hk
  change dst = entry (ring s) h0+16+word k at atDst
  rw [← atDst] at wr
  have inside : ByteTarget (storage s q) q dst := ⟨h0,hh,k,hk,atDst⟩
  have rdOk := z.safe.2.1 _ _ rdOk
  have wr := (z.safe.2.2.1 _ _).trans wr
  have updated : HasImage b (putByte m dst (byteAt q x.toNat)) := loaded e (z.push (laws e) inside (byteAt q x.toNat)).safe
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at rd rdOk wr updated cond last live src io pc idx value len0 mem dst0 amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      putByte,phase,copyPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,rd,rdOk,wr,updated,cond,last,live,src,io,pc,idx,value,len0,mem,dst0,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)


end Libp2p.CtlIdontwant.ARM64
