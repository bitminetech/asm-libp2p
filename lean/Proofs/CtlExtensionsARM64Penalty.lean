import Proofs.CtlExtensionsARM64Invariant
namespace Libp2p.CtlExtensions.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem penalty (e : CallBoundary b s q) (dup : repeated q) :
    ∃ t, Segment b s (penaltyPath.map (event b s q 0)) t ∧ Ready b s t q := by
  have flags := e.flags
  have selector := e.selector
  have mask : q.flags &&& 48#64 ≠ 0#64 := dup
  have all : Located b s penaltyPath ∧ trace b s penaltyPath = penaltyPath.map (event b s q 0) ∧
      Ready b s (roll b s penaltyPath) q := by
    simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr] at flags selector
    simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      Ready,penaltyPath,flags,selector,mask] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]) )

  obtain ⟨l,tr,next⟩ := all
  have run := l.run
  rw [tr] at run
  exact ⟨_,run,next⟩

end Libp2p.CtlExtensions.ARM64
