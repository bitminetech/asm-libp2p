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

theorem simAdvance {n : Nat} {k : Word} {a : Word} {j : Nat} {x : UInt8} (e : CallBoundary b s q) (_h : Fits q n)
    (inv : Inv prev b s t q n (.scan k j a)) (h0 : n < q.input.length) (h1 : byteAt q n = x.toBitVec) (h2 : j < 9) (h3 : ¬ x.toNat < 128) :
    Check prev b s t q ⟨.advance,n⟩ (n+1) (.scan k (j+1) (VarintGet.addGroup x j a)) := by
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
  have early : word (7*j) ≠ 63 := by
    intro eq
    have := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show 7*j < 2^64 by omega)] at this
    omega
  have test : ¬ x.toBitVec.toNat < 128 := h3
  have incr := nextShift j
  have sh : 7*j % 64 = 7*j := Nat.mod_eq_of_lt (by omega)
  have small : 7*j < 2^64 := by omega
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr] at lastVal live src io pc idx len key shift acc mem amb rd value ix incr
  simp only [word] at early check
  simp [word] at h0 h1 h2 h3 early test
  have high : ¬ x.toNat < 128 := by omega
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      lastVal,live,src,io,pc,idx,len,key,shift,acc,mem,amb,rd,value,ix,incr,h0,h1,h2,h3,check,early,test,sh,Nat.mod_eq_of_lt small,high] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.CtlExtensions.ARM64
