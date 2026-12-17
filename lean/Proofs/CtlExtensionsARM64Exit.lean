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
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def EndCheck (b : Word) (s t : State) (q : Request) :=
  let u := roll b t (endPath (lastValue q))
  Located b t (endPath (lastValue q)) ∧ trace b t (endPath (lastValue q)) = (endPath (lastValue q)).map (event b s q 0) ∧

  ptr u = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck (fresh : ¬repeated q) (e : CallBoundary b s q)
    (inv : EndReady b s t q (lastValue q)) :
    EndCheck b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,_,io⟩,pc,value,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  have link := kept.2 30 (by decide)
  have st0 : Stable (owned s q) s.mem s.mem := Stable.refl _ _
  have flags := e.flags
  have selector := e.selector
  have ww0 := e.writeFlags
  have st1 := st0.word (p:=arg s+16) (v:=marked q (lastValue q)) (fun _ x => actionPart 16 (by decide) x)
  have im0 := loaded e st0
  have im1 := loaded e st1
  refine ⟨?_,?_⟩
  case refine_2 =>
    unfold result reference
    rw [if_neg fresh]
    exact st1
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr,write] at flags selector live io pc value mem im0 im1 ww0 amb link
  by_cases h : lastValue q = 0#64 <;>
    simp [marked,h] at im1 <;>
    simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      EndCheck,endPath,Preserved,result,reference,marked,fresh,h,flags,selector,live,io,pc,value,mem,im0,im1,ww0,amb,link] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.CtlExtensions.ARM64
