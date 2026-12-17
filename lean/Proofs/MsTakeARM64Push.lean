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

theorem simPush {j : Nat}  (e : CallBoundary b s q) (h : Fits q j)
    (inv : Inv b s t q j (.outer)) (more : j < q.incoming.length) (room : size q j < q.capacity) :
    Check b s t q ⟨.push,j,0⟩ (j+1) (.scan 0 0) := by
  obtain ⟨⟨live,ps,src,io,taken,len,available,cap,buf⟩,pc,mem,kept⟩ := inv
  have st := intoOwned (stateStable s h)
  have im := loaded e st
  have amb := kept.1
  simp [ambient] at amb
  have sizeLim := smallSize e.valid h
  have countLim := e.valid.count
  have capLim := e.valid.capacity
  have jLim := h.1
  have cnt : word j < word q.incoming.length := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show q.incoming.length < 2^64 by omega)]; omega
  have fitsCap : word (size q j) < word q.capacity := by
    simp [word,BitVec.lt_def,Nat.mod_eq_of_lt (show size q j < 2^64 by omega),Nat.mod_eq_of_lt (show q.capacity < 2^64 by omega)]; omega
  have fromSource := sourceByte e h more

  have r := st.2.1 _ _ (e.body j more)
  have w := (st.2.2.1 _ _).trans (e.copy _ room)
  have wlen := (st.2.2.1 _ _).trans e.publish
  have st1 := byteStable st (.inl (copyPart s room)) (byteAt q.incoming j)
  have im1 := loaded e st1
  have w1 := (st1.2.2.1 _ _).trans e.publish

  have nf := (Step.push more room).fits h
  have im2 := loaded e (intoOwned (stateStable s nf))
  have eqSize : word (size q (j+1)) = word (size q j)+1 := by
    rw [show size q (j+1) = size q j+1 by simp [size,Nat.add_assoc],word,BitVec.ofNat_add]; rfl
  have eqJ : word (j+1) = word j+1 := by rw [word,BitVec.ofNat_add]; rfl
  have next : data s q (j+1) = write (put (data s q j) (buffer (ptr s)+word (size q j)) (byteAt q.incoming j))
      (ptr s+8) (word (size q (j+1))) := by rw [data,fill]
  rw [next,eqSize] at im2
  simp only [word] at cnt fitsCap
  simp [ptr,arg,actions,State.readReg64,r64,RegFile.read,word,Reg.lr,AtStage,updated,finish,put,write] at live ps src io taken len available cap buf pc mem im amb fromSource r w wlen im1 w1 im2 eqSize eqJ next
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,Outcome.code,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,actions,word,AtStage,updated,finish,put,write,
      live,ps,src,io,taken,len,available,cap,buf,pc,mem,im,amb,cnt,fitsCap,fromSource,r,w,wlen,im1,w1,im2,eqSize,eqJ,next] <;>
    (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]; simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.MsTake.ARM64
