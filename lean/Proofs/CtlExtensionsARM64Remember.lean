import Proofs.CtlExtensionsARM64Selection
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

theorem simRemember {prev : Word} {n : Nat} {o : Response} (e : CallBoundary b s q)
    (inv : Inv prev b s t q n (.report o)) (d0 : o.found = 1) (d1 : o.key = 80) :
    Located b t (decidePath .remember) ∧ trace b t (decidePath .remember) = (decidePath .remember).map (event b s q 0) ∧
    After b s (roll b t (decidePath .remember)) q o prev (some o.value) := by
  obtain ⟨lastVal,⟨live,src,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  have count := e.fields.2.1
  have reload := e.count
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr] at lastVal live src io pc found key value len idx mem d0 d1 amb count reload
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      EndReady,After,decidePath,lastVal,live,src,io,pc,found,key,value,len,idx,mem,d0,d1,amb,count,reload] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.CtlExtensions.ARM64
