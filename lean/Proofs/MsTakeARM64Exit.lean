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

def EndCheck (b : Word) (s t : State) (q : Request) :=
  let u := roll b t endPath
  Located b t endPath ∧ trace b t endPath = endPath.map (event b s q 0 0) ∧

  ptr u = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck (e : CallBoundary b s q) (h : Fits q (reference q).taken)
    (inv : Inv b s t q (reference q).taken (.report (reference q).width (reference q).outcome)) :
    EndCheck b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,_,_,io,taken,_⟩,⟨pc,outcome⟩,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  have link := kept.2 30 (by decide)
  have st := reportStable s h (reference q).width
  have st1 := st.word (p:=actions s+24) (v:=word (reference q).taken) (fun _ x => actionPart 24 (by decide) x)
  have st2 := st1.word (p:=actions s+32) (v:=(reference q).outcome.code) (fun _ x => actionPart 32 (by decide) x)
  have ww := (st.2.2.1 _ _).trans e.taken
  have ww1 := (st1.2.2.1 _ _).trans e.outcome

  have im := loaded e st
  have im1 := loaded e st1
  have im2 := loaded e st2
  refine ⟨?_,st2⟩
  simp [ptr,arg,actions,State.readReg64,r64,RegFile.read,word,Reg.lr,updated,write,data] at live io taken pc outcome mem im im1 im2 ww ww1 amb link
  simp [Begin,startPath,Inv,Frame,AtStage,updated,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,actions,word,wideZero,wideMask,wideTen,bitHigh,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,EndCheck,endPath,updated,Preserved,write,result,layout,data,
      live,io,taken,pc,outcome,mem,im,im1,im2,ww,ww1,amb,link] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.MsTake.ARM64
