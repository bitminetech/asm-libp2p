import Proofs.SortScoreARM64Flow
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

private def part0Path : List (Fin 58) := [32, 33, 34]

private theorem part0 (e : CallBoundary b s q)
    (h : AtOld b s t q m i j x (q.score y)) (z : Data s q xs m)
    (sign : (q.score y < 0x8000000000000000))
    : ∃ u, Segment b t (phase b s j y part0Path) u ∧ (Frame b s u q m 160 i ∧ Carry u q (j+1) x ∧ r64 u .x7 = q.score y ∧ r64 u .x10 = word j) := by
  apply runPhase (xs:=part0Path)
  obtain ⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw,prev⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  simp only [BitVec.reduceOfNat, BitVec.lt_def, BitVec.reduceToNat] at sign
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held raw prev
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      part0Path,sign,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,prev,amb,e.running,BitVec.lt_def,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

private def part1Path : List (Fin 58) := [40]

private theorem part1 (e : CallBoundary b s q)
    (h : (Frame b s t q m 160 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = q.score y ∧ r64 t .x10 = word j)) (z : Data s q xs m)
    : ∃ u, Segment b t (phase b s j y part1Path) u ∧ ((Frame b s u q m 164 i ∧ Carry u q (j+1) x ∧ r64 u .x7 = q.score y ∧ r64 u .x10 = word j) ∧ r64 u .x9 = 0x7ff0000000000000) := by
  apply runPhase (xs:=part1Path)
  obtain ⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw,prev⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held raw prev
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      part1Path,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,prev,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

private def part2Path : List (Fin 58) := [41, 42]

private theorem part2 {cutoff : Word} (e : CallBoundary b s q)
    (h : ((Frame b s t q m 164 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = q.score y ∧ r64 t .x10 = word j) ∧ r64 t .x9 = cutoff)) (z : Data s q xs m)
    (limit : ¬(cutoff < q.score y))
    : ∃ u, Segment b t (phase b s j y part2Path) u ∧ (Frame b s u q m 172 i ∧ Carry u q (j+1) x ∧ r64 u .x7 = q.score y ∧ r64 u .x10 = word j) := by
  apply runPhase (xs:=part2Path)
  obtain ⟨⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw,prev⟩,bound⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held raw prev bound
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      part2Path,limit,bound,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,prev,bound,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

private def part3Path : List (Fin 58) := [43]

private theorem part3 (e : CallBoundary b s q)
    (h : (Frame b s t q m 172 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = q.score y ∧ r64 t .x10 = word j)) (z : Data s q xs m)
    : ∃ u, Segment b t (phase b s j y part3Path) u ∧ ((Frame b s u q m 176 i ∧ Carry u q (j+1) x ∧ r64 u .x7 = q.score y ∧ r64 u .x10 = word j) ∧ r64 u .x9 = 0x8000000000000000) := by
  apply runPhase (xs:=part3Path)
  obtain ⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw,prev⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held raw prev
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      part3Path,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,prev,amb,e.running,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

private def part4Path : List (Fin 58) := [44, 45]

private theorem part4 (e : CallBoundary b s q)
    (h : ((Frame b s t q m 176 i ∧ Carry t q (j+1) x ∧ r64 t .x7 = q.score y ∧ r64 t .x10 = word j) ∧ r64 t .x9 = 0x8000000000000000)) (z : Data s q xs m)
    (sign : (q.score y < 0x8000000000000000)) (limit : ¬(0x7ff0000000000000 < q.score y))
    : ∃ u, Segment b t (phase b s j y part4Path) u ∧ AtCmp b s u q m i j x (key 0 (q.score y)) := by
  apply runPhase (xs:=part4Path)
  obtain ⟨⟨⟨pc,live,ptrEq,tblEq,count,idx,mem,kept⟩,⟨inner,saved,held⟩,raw,prev⟩,bound⟩ := h
  have amb := kept.1
  simp [ambient] at amb
  have imageNow : HasImage b m := loaded e z.safe
  simp only [BitVec.reduceOfNat, BitVec.lt_def, BitVec.reduceToNat] at sign limit
  simp [ptr,arg,table,State.readReg64,r64,RegFile.read,Reg.lr] at pc live ptrEq tblEq count idx mem  inner saved held raw prev bound
  simp [Frame,AtPhase,AtNew,AtOld,AtCmp,Carry,Kept,Preserved,trace,Located,roll,phase,mark,ptr,arg,table,
      scalar,r64,address,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,State.setPState,RegFile.read,
      RegFile.write,Reg.lr,ambient,allowed,evalAddrMode,MemWidth.bytes,extendVal,
      OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      part4Path,sign,limit,key,bound,pc,live,ptrEq,tblEq,count,idx,mem,inner,saved,held,raw,prev,bound,amb,e.running,BitVec.lt_def,imageNow] <;>
    (try intro i hi; (try simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide)]); try simpa [State.readReg64,RegFile.read] using kept.2 i hi)

theorem oldPosRun (e : CallBoundary b s q)
    (h : AtOld b s t q m i j x (q.score y)) (z : Data s q xs m)
    (sign : (q.score y < 0x8000000000000000)) (limit : ¬(0x7ff0000000000000 < q.score y))
    : ∃ u, Segment b t (phase b s j y oldPosPath) u ∧ AtCmp b s u q m i j x (key 0 (q.score y)) := by
  obtain ⟨a,head,left⟩ := part0 (y:=y) e h z sign
  obtain ⟨v,one,z1⟩ := part1 e left z
  obtain ⟨w,two,z2⟩ := part2 e z1 z limit
  obtain ⟨c,three,z3⟩ := part3 e z2 z
  obtain ⟨d,tail,done⟩ := part4 e z3 z sign limit
  exact ⟨d,head.append (one.append (two.append (three.append tail))),done⟩

end Libp2p.SortScore.ARM64
