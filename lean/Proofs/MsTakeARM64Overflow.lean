import Proofs.MsTakeARM64Invariant
namespace Libp2p.MsTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem simOverflow {j : Nat} {a : Word} (e : CallBoundary b s q) (h : Fits q j)
    (inv : Inv b s t q j (.scan 9 a)) (extra : 10 < size q j) (byte : byteAt (prefixBytes q j) 9 = 128 ∨ byteAt (prefixBytes q j) 9 = 129) :
    Check b s t q ⟨.overflow,j,9⟩ j (.report none .invalid) := by
  obtain ⟨⟨live,ps,src,io,taken,len,available,cap,buf⟩,⟨pc,idx,shift,acc⟩,mem,kept⟩ := inv
  have st := intoOwned (stateStable s h)
  have im := loaded e st
  have amb := kept.1
  simp [ambient] at amb
  have sz := smallSize e.valid h
  have inside : 9 < size q j := by omega
  have check : word 9 < word (size q j) := by
    rw [BitVec.lt_def];simp [word, Nat.mod_eq_of_lt (show size q j < 2^64 by omega)];omega
  have readByte := savedByte e h 9 inside
  have rd := st.2.1 _ _ (e.saved 9 (Nat.lt_of_lt_of_le inside h.2))
  have nz : byteAt (prefixBytes q j) 9 ≠ 0 := by rcases byte with eq|eq <;> rw [eq] <;> decide
  have mask : byteAt (prefixBytes q j) 9 &&& 254 = 128 := by rcases byte with eq|eq <;> rw [eq] <;> decide
  have lenTest : word (size q j) ≠ 10 := by
    intro eq
    have t := congrArg BitVec.toNat eq
    simp [word,Nat.mod_eq_of_lt (show size q j < 2^64 by omega)] at t
    omega
  simp only [word] at check
  simp [ptr,arg,actions,State.readReg64,r64,RegFile.read,word,Reg.lr,AtStage,updated,finish,put,write] at live ps src io taken len available cap buf pc idx shift acc mem im amb readByte rd nz mask lenTest
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,AtStage,updated,finish,put,write,
      live,ps,src,io,taken,len,available,cap,buf,pc,idx,shift,acc,mem,im,amb,check,readByte,rd,nz,mask,lenTest] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.MsTake.ARM64
