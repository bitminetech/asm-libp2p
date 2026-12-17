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

theorem chooseWrap (hwrap : head+1 = q.slots) (e : CallBoundary b s q)
    (h : Pending b s t q m 408 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q choosePath ++ phase b s q wrapPath) u ∧ Header b s u q m o head := by
  apply runPhase (xs:=choosePath ++ wrapPath)
  obtain ⟨last,⟨live,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s+48) = head := z.cursor
  have rdOk : m.canRead (arg s+48) 8 = true := z.safe.2.1 _ _ (e.headerR 6 (by decide))
  have slots : m.read64 (arg s+16) = q.slots := z.slots
  have slotsOk : m.canRead (arg s+16) 8 = true := z.safe.2.1 _ _ (e.headerR 2 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at hwrap rd rdOk slots slotsOk last live src io pc idx value len mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      CtlIdontwant.entry,bump,phase,choosePath,wrapPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,hwrap,rd,rdOk,slots,slotsOk,last,live,src,io,pc,idx,value,len,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem chooseNext (hwrap : head+1 ≠ q.slots) (e : CallBoundary b s q)
    (h : Pending b s t q m 408 o.next o.value o.length)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q choosePath) u ∧ Header b s u q m o head := by
  apply runPhase (xs:=choosePath)
  obtain ⟨last,⟨live,src,io⟩,pc,idx,value,len,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s+48) = head := z.cursor
  have rdOk : m.canRead (arg s+48) 8 = true := z.safe.2.1 _ _ (e.headerR 6 (by decide))
  have slots : m.read64 (arg s+16) = q.slots := z.slots
  have slotsOk : m.canRead (arg s+16) 8 = true := z.safe.2.1 _ _ (e.headerR 2 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at hwrap rd rdOk slots slotsOk last live src io pc idx value len mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      CtlIdontwant.entry,bump,phase,choosePath,wrapPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,hwrap,rd,rdOk,slots,slotsOk,last,live,src,io,pc,idx,value,len,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem moveHead (e : CallBoundary b s q)
    (h : Header b s t q m o head)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q movePath) u ∧ Copying b s u q (write m (arg s+48) (bump q head)) 444 o.next o.value o.length (entry (ring s) head) := by
  apply runPhase (xs:=movePath)
  obtain ⟨⟨⟨last,⟨live,src,io⟩,pc,idx,value,len,mem,kept⟩,dst0⟩,advance⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have wr : m.canWrite (arg s+48) 8 = true := (z.safe.2.2.1 _ _).trans (e.headerW 6 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at wr last live src io pc idx value len mem dst0 advance amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,movePath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,wr,last,live,src,io,pc,idx,value,len,mem,dst0,advance,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)


end Libp2p.CtlIdontwant.ARM64
