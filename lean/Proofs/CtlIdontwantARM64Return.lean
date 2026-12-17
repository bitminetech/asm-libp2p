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

theorem returnZero (e : CallBoundary b s q)
    (h : ExitAt b s t m)
    (z : Ready (storage s q) q m left head) :
    ∃ u, Segment b t (phase b s q exitPath) u ∧ ptr u = 0 ∧ u.mem = m ∧ Preserved s u := by
  apply runPhase (xs:=exitPath)
  obtain ⟨pc,live,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have lr := kept.2 30#5 (by decide)
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,ring,word,storage,source,State.readReg64,r64,RegFile.read,Reg.lr] at lr pc live mem amb
  simp [Inv,Frame,AtStage,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      Preserved,phase,exitPath,mark,ring,storage,source,Pending,Notice,Copying,Waiting,ExitAt,Review,Header,imageNow,lr,pc,live,mem,amb] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)


end Libp2p.CtlIdontwant.ARM64
