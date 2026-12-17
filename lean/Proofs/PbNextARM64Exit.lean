import Proofs.PbNextARM64Invariant
namespace Libp2p.PbNext.ARM64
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
  let u := roll b t endPath
  Located b t endPath ∧ trace b t endPath = endPath.map (event b s q 0) ∧

  ptr u = 0 ∧ u.mem = result s q ∧ Preserved s u

theorem finishCheck {n : Nat} (e : CallBoundary b s q)
    (inv : Inv b s t q n (.report (reference q))) :
    EndCheck b s t q ∧ Stable (owned s q) s.mem (result s q) := by

  obtain ⟨⟨live,_,io⟩,⟨pc,found,key,value,len,idx⟩,mem,kept⟩ := inv
  have amb := kept.1
  simp [ambient] at amb
  have link := kept.2 30 (by decide)
  have st0 : Stable (owned s q) s.mem s.mem := Stable.refl _ _
  have st1 := st0.word (p:=arg s) (v:=((reference q).found)) (fun _ x => actionPart 0 (by decide) (by simpa [word] using x))
  have ww0 := (st0.2.2.1 _ _).trans e.write0
  have st2 := st1.word (p:=arg s+8) (v:=((reference q).key >>> 3)) (fun _ x => actionPart 8 (by decide) x)
  have ww1 := (st1.2.2.1 _ _).trans e.write1
  have st3 := st2.word (p:=arg s+16) (v:=((reference q).key &&& 7)) (fun _ x => actionPart 16 (by decide) x)
  have ww2 := (st2.2.2.1 _ _).trans e.write2
  have st4 := st3.word (p:=arg s+24) (v:=((reference q).value)) (fun _ x => actionPart 24 (by decide) x)
  have ww3 := (st3.2.2.1 _ _).trans e.write3
  have st5 := st4.word (p:=arg s+32) (v:=((reference q).length)) (fun _ x => actionPart 32 (by decide) x)
  have ww4 := (st4.2.2.1 _ _).trans e.write4
  have st6 := st5.word (p:=arg s+40) (v:=((reference q).next)) (fun _ x => actionPart 40 (by decide) x)
  have ww5 := (st5.2.2.1 _ _).trans e.write5
  have im0 := loaded e st0
  have im1 := loaded e st1
  have im2 := loaded e st2
  have im3 := loaded e st3
  have im4 := loaded e st4
  have im5 := loaded e st5
  have im6 := loaded e st6
  refine ⟨?_,st6⟩
  simp [ptr,arg,word,AtStage,State.readReg64,r64,RegFile.read,Reg.lr,write] at live io pc found key value len idx mem im0 im1 im2 im3 im4 im5 im6 ww0 ww1 ww2 ww3 ww4 ww5 amb link
  simp [Begin,startPath,Inv,Frame,AtStage,Check,blockTrace,path,event,trace,Located,roll,Kept,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,e.start,e.running,e.code,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      ptr,arg,word,empty,invalid,scalarResult,wideZero,wideLow,VarintGet.addGroup,VarintGet.lowGroup,BitVec.zeroExtend,addByte,write,
      EndCheck,endPath,Preserved,result,layout,live,io,pc,found,key,value,len,idx,mem,im0,im1,im2,im3,im4,im5,im6,ww0,ww1,ww2,ww3,ww4,ww5,amb,link] <;>
    (intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.PbNext.ARM64
