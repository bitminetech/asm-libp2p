import Proofs.McDropTailX86_64Saved
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem middle (e : Boundary r b s q) (nz : q.used ≠ 0) (h : AfterFree b s t q) :
    ∃ u, Segment r b t (middleTrace b s q) u ∧ ToDel b s u q := by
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
  obtain ⟨⟨live,kept⟩,sp,pc,mem⟩ := h
  have target := e.delPC
  let xs : List (Fin 21) := [7,8,9,10,11,12,13,14,15,16,17,18]
  simp [postCount,postMark,count,flag,ptr,arg,writeWord,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    at v0 v1 v2 v3 v4 v5 im2 im3 target sub
  have check : Located b t xs ∧ trace t xs = middleTrace b s q ∧ ToDel b s (roll t xs) q := by
    simp [ToDel,Fixed,Kept,xs,roll,trace,Located,effect,load,store,callEffect,branch,observationAt,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Cpu.undefBit,Value.writeView,BitVec.sub_eq_add_neg,BitVec.add_assoc,writeWord,
      ShellSize.X86_64.trunc_quad,middleTrace,ptr,arg,count,slot,flag,cells,table,postPush,postCount,postMark,
      live,pc,sp,mem,im,im2,im3,v0,v1,v2,v3,v4,v5,sub,target]
    exact ⟨kept,BitVec.add_comm ..⟩
  obtain ⟨loc,tr,ready⟩ := check
  have grant : ∀ o ∈ trace t xs, permits r o := by
    rw [tr]
    have rd0 : r.read (frame s+32) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 5 (by decide)).1
    have rd1 : r.read (frame s+40) 8 := by
      simpa [slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using (e.stack 6 (by decide)).1
    have wr : r.write (slot s) 8 := by simpa [word] using (e.stack 0 (by decide)).2
    simp [middleTrace,permits,rd0,rd1,wr,e.row,e.clear,e.counter,e.write,e.entries,e.index]
    exact ⟨rd0,rd1,e.row,e.entries,e.index⟩
  have run := loc.run e.code grant
  rw [tr] at run
  exact ⟨_,run,ready⟩

end Libp2p.McDropTail.X86_64
