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

def ReviewAt (b : Word) (s t : State) (_q : Request) (m : Memory) :=
  t.pc = b+48 ∧ (r64 t .x2) = ring s ∧ ptr t = ptr s ∧ arg t = arg s ∧
  t.status = .Running ∧ t.mem = m ∧ Kept s t

theorem disabled (off : q.slots = 0) (e : CallBoundary b s q)
    :
    ∃ u, Segment b s (phase b s q noSlotPath) u ∧ ExitAt b s u s.mem := by
  apply runPhase (xs:=noSlotPath)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have imageNow : HasImage b s.mem := e.code
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at off sl slOk
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,noSlotPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,off,sl,slOk] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]))

theorem atLimit (off : q.slots ≠ 0) (full : ¬ q.count < q.maxMessages) (e : CallBoundary b s q)
    :
    ∃ u, Segment b s (phase b s q fullPath) u ∧ ExitAt b s u s.mem := by
  apply runPhase (xs:=fullPath)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have ct := e.countIn
  have lim := e.maxMessagesIn
  have ctOk := e.headerR 7 (by decide)
  have limOk := e.headerR 3 (by decide)
  have imageNow : HasImage b s.mem := e.code
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at off sl slOk full ct lim ctOk limOk
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,fullPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,off,sl,slOk,full,ct,lim,ctOk,limOk] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]))

theorem countOne (off : q.slots ≠ 0) (full : q.count < q.maxMessages) (e : CallBoundary b s q)
    :
    ∃ u, Segment b s (phase b s q countedPath) u ∧ Review b s u q (write s.mem (arg s+56) (q.count+1)) := by
  apply runPhase (xs:=countedPath)
  have sl := e.slotsIn
  have slOk := e.headerR 2 (by decide)
  have ct := e.countIn
  have lim := e.maxMessagesIn
  have ctOk := e.headerR 7 (by decide)
  have limOk := e.headerR 3 (by decide)
  have wr := e.headerW 7 (by decide)
  have imageNow : HasImage b s.mem := e.code
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at off sl slOk full ct lim ctOk limOk wr
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,countedPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,off,sl,slOk,full,ct,lim,ctOk,limOk,wr] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]))

theorem available (nz : left ≠ 0) (e : CallBoundary b s q)
    (h : Review b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q checkPath) u ∧ ReviewAt b s u q m := by
  apply runPhase (xs:=checkPath)
  obtain ⟨pc,last,ptr0,io,live,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s+32) = left := z.budget
  have rdOk : m.canRead (arg s+32) 8 = true := z.safe.2.1 _ _ (e.headerR 4 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at nz rd rdOk pc last ptr0 io live mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,checkPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,nz,rd,rdOk,pc,last,ptr0,io,live,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem depleted (nz : left = 0) (e : CallBoundary b s q)
    (h : Review b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q checkPath) u ∧ ExitAt b s u m := by
  apply runPhase (xs:=checkPath)
  obtain ⟨pc,last,ptr0,io,live,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s+32) = left := z.budget
  have rdOk : m.canRead (arg s+32) 8 = true := z.safe.2.1 _ _ (e.headerR 4 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at nz rd rdOk pc last ptr0 io live mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,checkPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,nz,rd,rdOk,pc,last,ptr0,io,live,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem startParser (e : CallBoundary b s q)
    (h : ReviewAt b s t q m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q initPath) u ∧ Inv (ring s) b {s with mem := m} u q 0 .initial := by
  apply runPhase (xs:=initPath)
  obtain ⟨pc,last,ptr0,io,live,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have rd : m.read64 (arg s) = word q.offset := by simpa [storage,word] using z.offset
  have rdOk : m.canRead (arg s) 8 = true := z.safe.2.1 _ _ (by simpa [word] using e.headerR 0 (by decide))
  have len : m.read64 (arg s+8) = word q.input.length := z.size
  have lenOk : m.canRead (arg s+8) 8 = true := z.safe.2.1 _ _ (e.headerR 1 (by decide))
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at rd rdOk len lenOk pc last ptr0 io live mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      phase,initPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,ReviewAt,Header,imageNow,rd,rdOk,len,lenOk,pc,last,ptr0,io,live,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)


end Libp2p.CtlIdontwant.ARM64
