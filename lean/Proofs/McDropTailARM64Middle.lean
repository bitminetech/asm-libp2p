import Proofs.McDropTailARM64Saved
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem middle (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : AfterFree b s t q) :
    ∃ u, Segment b t (middleTrace b s q) u ∧ ToDel b s u q := by
  have freeSt := releaseStable s b q
  have markSt := markStable s b q
  have cntSt := countStable s b q
  have im := loaded e (widenBefore freeSt)
  have im2 := loaded e (widenMarked markSt)
  have im3 := loaded e (widenPrior cntSt)
  obtain ⟨v0,v1⟩ := stackWords e
  obtain ⟨row,entries,index,_⟩ := e.data.2 nz
  have v2 := (keep freeSt e.rowApart).trans row
  have v3 := (keep markSt e.unmarked).trans e.data.1
  have v4 := (keep cntSt e.entriesApart).trans entries
  have v5 := (keep cntSt e.indexApart).trans index
  have sub := (countFacts e.valid nz).2
  obtain ⟨⟨live,sp,am,regs⟩,pc,mem⟩ := h
  have al := spAlignedOf t (by rw [sp]; exact frameAligned e)
  have rd0 := freeSt.2.1 _ _ (e.stack 2 (by decide)).1
  have rd1 := freeSt.2.1 _ _ (e.stack 3 (by decide)).1
  have rd2 := freeSt.2.1 _ _ e.row
  have wr1 := (freeSt.2.2.1 _ _).trans e.clear
  have rd3 := markSt.2.1 _ _ e.counter
  have wr2 := (markSt.2.2.1 _ _).trans e.write
  have rd4 := cntSt.2.1 _ _ e.entries
  have rd5 := cntSt.2.1 _ _ e.index
  let xs : List (Fin 23) := [8,9,10,11,12,13,14,15,16,17,18,19,20]
  have reg (i : BitVec 5) (hi : 16 ≤ i.toNat) (h29 : i ≠ 29#5) (h30 : i ≠ 30#5) :
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := regs i hi h29 h30
  simp [postCount,postMark,count,flag,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,State.spAligned,sp,word,BitVec.add_assoc]
    at v0 v1 v2 v3 v4 v5 sub im2 im3 al rd0 rd1 rd2 rd3 rd4 rd5 wr1 wr2 reg
  have check : Located b t xs ∧ trace b t xs = middleTrace b s q ∧ ToDel b s (roll b t xs) q := by
    simp (config := {decide := true}) [xs,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.spAligned,RegFile.read,RegFile.write,Reg.lr,Reg.x29,allowed,ToDel,Fixed,Kept,
      ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,postPush,postCount,postMark,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,middleTrace,count,flag,cells,table,word,
      pc,sp,live,mem,im,im2,im3,v0,v1,v2,v3,v4,v5,sub,al,rd0,rd1,rd2,rd3,rd4,rd5,wr1,wr2]
    constructor
    · simp [ambient,sp,live] at am ⊢
      exact am
    intro i hi a d
    simpa [smallReg (j:=0#5) hi (by decide),smallReg (j:=1#5) hi (by decide),smallReg (j:=2#5) hi (by decide),smallReg (j:=3#5) hi (by decide),d] using reg i hi a d
  obtain ⟨loc,tr,ready⟩ := check
  have run := loc.run
  rw [tr] at run
  exact ⟨_,run,ready⟩

end Libp2p.McDropTail.ARM64
