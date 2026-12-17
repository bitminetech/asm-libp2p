import Proofs.McPutRISCV64Timing
import Proofs.McPutRISCV64Bound
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem publicTrace : PublicTraceClaim := by
  intro c d p s t es et b st a o sp entries idx cap head used probe cells eviction
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,sp]
  have roweq : c.row = d.row := by simp only [Call.row,row,position,stride,st,head,entries,o]
  have index : c.index = d.index := by simp only [Call.index,indexBase,st,idx]
  have fullEq : full c.q ↔ full d.q := by simp only [full,used,cap]
  have wrapEq : wraps c.q ↔ wraps d.q := by simp only [wraps,head,cap]
  refine ⟨x,y,left,right,?_,?_,?_,?_,?_,?_⟩
  · simp only [startPath,b,st,f]
  · simp only [dropSetup,fullEq,dropPath,b,st,a]
  · unfold dropTrace
    by_cases h : full c.q
    · rw [if_pos h,if_pos (fullEq.mp h)]
      simp only [Call.drop,b,index,a,f,st,entries,eviction h]
    · rw [if_neg h,if_neg (mt fullEq.mpr h)]
  · simp only [indexPath,b,a,f]
  · simp only [probeTrace,b,index,a,probe,cells]
  · have loop : loopPath c = loopPath d := by
      funext n
      simp only [loopPath,cursor,row,position,stride,st,head,entries,o,b]
    simp only [postPath,reloadPath,fillPath,resetPath,loop,testPath,wrapPath,exitPath,wrapEq,roweq,b,a,st,o,f]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe run,McDropTail.RISCV64.equal,IdxAdd.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,McDropTail.RISCV64.equal.timing,
    IdxAdd.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound e run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩





end Libp2p.McPut.RISCV64
