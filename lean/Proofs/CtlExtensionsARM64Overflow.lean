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

theorem simOverflow {n : Nat} {k : Word} {a : Word} {x : UInt8} (e : CallBoundary b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.scan k 9 a)) (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : x ≠ 0) :
    Check prev b s t q ⟨.overflow,n⟩ 0 (.report invalid) := by
  obtain ⟨lastVal,⟨live,src,io⟩,⟨pc,idx,len,key,shift,acc⟩,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  have := e.valid.count
  unfold Fits at _h
  have check : word n < word q.input.length ↔ n < q.input.length := by
    rw [BitVec.lt_def]
    simp [word,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.input.length < 2^64 by omega)]
  have rd := e.body n h0
  have value := e.fields.2.2 n h0
  rw [h1] at value
  have ix := nextIndex n
  have nz : x.toBitVec ≠ 0 := fun h => h2 (UInt8.toBitVec_inj.mp h)
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr] at lastVal live src io pc idx len key shift acc mem amb rd value ix
  simp only [word] at check
  simp [word] at h0 h1 h2 nz
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      lastVal,live,src,io,pc,idx,len,key,shift,acc,mem,amb,rd,value,ix,h0,h1,h2,check,nz] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.CtlExtensions.ARM64
