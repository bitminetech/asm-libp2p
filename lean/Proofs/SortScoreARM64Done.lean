import Proofs.SortScoreARM64Scaled
namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Peer} {i j : Nat} {x y : Peer}

theorem doneRun (e : CallBoundary b s q)
    (h : AtPhase b s t q m (.outer i)) (z : Data s q xs m)
    (endList : ¬word i < word q.input.length)
    : ∃ u, Segment b t (phase b s 0 0 donePath) u ∧ ptr u = 0 ∧ u.mem = m ∧ Preserved s u := by
  apply runPhase (xs:=donePath)
  obtain ⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  have lr := kept.2 30#5 (by decide)
  simp [State.readReg64, RegFile.read] at lr
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      donePath,scaled,inc,fieldSum,endList,lr,pc,live,ptrEq,tblEq,count,idx,mem,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.SortScore.ARM64
