import Proofs.CandidatesARM64Flow
namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Index} {i j : Nat}

theorem scaled (p : Word) (i : Nat) : p + (word i <<< 2) = cell p i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg (p + ·) (indexOffset i)

theorem inc (i : Nat) : word i + 1#64 = word (i+1) := (succWord i).symm

theorem truncate (i : Nat) : (word i).setWidth 32 = BitVec.ofNat 32 i := by
  exact BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64) i

theorem cmpRun (e : CallBoundary b s q)
    (h : Frame b s t q m 276 i j ∧ r64 t .x6 = key 18446744073709551615#64 (q.rows i).score ∧ r64 t .x7 = key 0#64 q.floor) (z : Data s q xs m)
    (branch : ¬(key 18446744073709551615#64 (q.rows i).score < key 0#64 q.floor))
    : ∃ u, Segment b t (phase b s q i j cmpPath) u ∧ Frame b s u q m 284 i j := by
  apply runPhase (xs:=cmpPath)
  obtain ⟨⟨pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0,held1⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.full

  simp [ptr,arg,peers,column,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq argEq pEq cEq idx outCount mem  held0 held1
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      cmpPath,branch,pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,held1,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem cmpOther (e : CallBoundary b s q)
    (h : Frame b s t q m 276 i j ∧ r64 t .x6 = key 18446744073709551615#64 (q.rows i).score ∧ r64 t .x7 = key 0#64 q.floor) (z : Data s q xs m)
    (branch : (key 18446744073709551615#64 (q.rows i).score < key 0#64 q.floor))
    : ∃ u, Segment b t (phase b s q i j cmpPath) u ∧ Frame b s u q m 292 i j := by
  apply runPhase (xs:=cmpPath)
  obtain ⟨⟨pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩,held0,held1⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.full

  simp [ptr,arg,peers,column,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq argEq pEq cEq idx outCount mem  held0 held1
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      cmpPath,branch,pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,held0,held1,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.Candidates.ARM64
