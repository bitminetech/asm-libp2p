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

theorem statusRun (e : CallBoundary b s q)
    (h : Frame b s t q m 20 i j) (z : Data s q xs m)
    (branch : (q.rows i).state = 1)
    (fit : i < q.count)
    : ∃ u, Segment b t (phase b s q i j statusPath) u ∧ Frame b s u q m 32 i j := by
  apply runPhase (xs:=statusPath)
  obtain ⟨pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.full
  have valueState := (z.inputs e i fit).1
  have allowstate := e.sourceR _ _ (.state fit)
  have permitstate := z.safe.2.1 _ _ allowstate
  simp [peers,column,arg,ptr,State.readReg64,RegFile.read] at valueState allowstate permitstate
  try simp [Ne] at branch
  have cmp : ((q.rows i).state.setWidth 64 = 1#64) ↔ (q.rows i).state = 1 := by
    constructor
    · intro h
      have h' := congrArg (BitVec.setWidth 32) h
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq] at h'
      exact h'
    · intro h; rw [h]; rfl
  simp [ptr,arg,peers,column,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      statusPath,branch,valueState,allowstate,permitstate,cmp,pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem statusOther (e : CallBoundary b s q)
    (h : Frame b s t q m 20 i j) (z : Data s q xs m)
    (branch : ¬((q.rows i).state = 1))
    (fit : i < q.count)
    : ∃ u, Segment b t (phase b s q i j statusPath) u ∧ Frame b s u q m 292 i j := by
  apply runPhase (xs:=statusPath)
  obtain ⟨pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,kept⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.full
  have valueState := (z.inputs e i fit).1
  have allowstate := e.sourceR _ _ (.state fit)
  have permitstate := z.safe.2.1 _ _ allowstate
  simp [peers,column,arg,ptr,State.readReg64,RegFile.read] at valueState allowstate permitstate
  try simp [Ne] at branch
  have cmp : ((q.rows i).state.setWidth 64 = 1#64) ↔ (q.rows i).state = 1 := by
    constructor
    · intro h
      have h' := congrArg (BitVec.setWidth 32) h
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq] at h'
      exact h'
    · intro h; rw [h]; rfl
  simp [ptr,arg,peers,column,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq argEq pEq cEq idx outCount mem
  simp [Frame,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,peers,column,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      statusPath,branch,valueState,allowstate,permitstate,cmp,pc,live,ptrEq,argEq,pEq,cEq,idx,outCount,mem,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

end Libp2p.Candidates.ARM64
