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

variable {prev : Word} {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem simNarrow {n : Nat} {a : Word} (e : CallBoundary b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.parsed 0 a)) (h0 : ¬ a < 8) (_h1 : a &&& 7 ≠ 0) (_h2 : a &&& 7 ≠ 2) (_h3 : a &&& 7 ≠ 1) (h4 : a &&& 7 = 5) (h5 : ¬ word q.input.length - word n < 4) :
    Check prev b s t q ⟨.narrow,n⟩ n (.fixed a 4 0 0) := by
  obtain ⟨lastVal,⟨live,src,io⟩,⟨pc,idx,len,key,acc⟩,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr] at lastVal live src io pc idx len key acc mem amb
  simp only [word] at h5
  have positive : ¬ a < 8#64 := h0
  have fits : ¬ BitVec.ofNat 64 q.input.length - BitVec.ofNat 64 n < 4#64 := h5
  simp [word] at h0 _h1 _h2 _h3 h4 h5
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      lastVal,live,src,io,pc,idx,len,key,acc,mem,amb,h0,_h1,_h2,_h3,h4,h5,positive,fits] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.CtlExtensions.ARM64
