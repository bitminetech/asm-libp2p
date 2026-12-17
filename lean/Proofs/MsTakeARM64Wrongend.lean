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

theorem simWrongend {j : Nat} {k : Nat} {v : Word} (e : CallBoundary b s q) (h : Fits q j)
    (inv : Inv b s t q j (.check k v)) (nz : v ≠ 0) (room : ¬word q.capacity - word k < v) (done : ¬word (size q j) < v + word k) (pos : 0 < size q j) (last : byteAt (prefixBytes q j) (size q j - 1) ≠ 10) :
    Check b s t q ⟨.wrongEnd,j,0⟩ j (.report (some k) .invalid) := by
  obtain ⟨⟨live,ps,src,io,taken,len,available,cap,buf⟩,⟨pc,idx,acc⟩,mem,kept⟩ := inv
  have st := intoOwned (stateStable s h)
  have im := loaded e st
  have amb := kept.1
  simp [ambient] at amb

  have lim := h.2
  have saved := reportStable s h (some k)
  have finalImage := loaded e saved
  have addr := lastAddress (ptr s) pos
  have rd := e.saved (size q j-1) (by omega)
  have savedByte := finalByte e h pos (word k)
  have grant := saved.2.1 _ _ rd
  have ww := (st.2.2.1 _ _).trans e.width
  rw [addr] at savedByte
  simp only [word] at room done
  simp [ptr,arg,actions,State.readReg64,r64,RegFile.read,word,Reg.lr,AtStage,updated,finish,put,write] at live ps src io taken len available cap buf pc idx acc mem im amb nz pos last finalImage addr savedByte ww grant
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,AtStage,updated,finish,put,write,
      live,ps,src,io,taken,len,available,cap,buf,pc,idx,acc,mem,im,amb,nz,room,done,pos,last,finalImage,addr,savedByte,ww,grant] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.MsTake.ARM64
