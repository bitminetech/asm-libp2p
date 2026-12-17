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

theorem putRun (e : CallBoundary b s q)
    (h : AtPhase b s t q m (.place i j x)) (z : Data s q xs m)
    (fit : j < q.input.length)
    : ∃ u, Segment b t (phase b s j 0 putPath) u ∧ AtPhase b s u q (m.write32 (cell (ptr s) j) x) (.outer (i+1)) := by
  apply runPhase (xs:=putPath)
  obtain ⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  have after := loaded e (Data.set e z fit x).safe
  have wr : m.canWrite (cell (ptr s) j) 4 = true := (z.safe.2.2.1 _ _).trans (e.listW _ fit)
  simp [ptr,State.readReg64,RegFile.read] at after wr
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      putPath,scaled,inc,fieldSum,after,wr,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.SortScore.ARM64
