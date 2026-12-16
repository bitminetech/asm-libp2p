import Proofs.ConnNewRISCV64Bound
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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
  intro c d p s t es et b st a o sp layout sl qu heap
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,sp]
  have row : c.row = d.row := by rw [Call.row,Call.row,st,sl]
  refine ⟨_,_,left,right,?_,?_,?_⟩
  · have hn : needsHeap c.q ↔ needsHeap d.q := by simp only [needsHeap,sl,qu]
    have recEq : rx c.q = rx d.q := by rw [rx,rx,heap]
    have sel : selectPath c = selectPath d := by
      rw [selectPath,selectPath,sl]
      simp only [test,flags,b,f,o,a]
    have recp : receivePath c = receivePath d := by
      rw [receivePath,receivePath,recEq]
      simp only [receive,release,install,b,f,o,row]
    have off : offset c.q = offset d.q := by rw [offset,offset,qu,recEq,sl]
    have head : initial c = initial d := by simp only [initial,b,f,st]
    have hp : heapPath c = heapPath d := by simp only [heapPath,b,f]
    have pub : publishPath c = publishPath d := by simp only [publishPath,b,f,st,a,row]
    have last : epilogue c = epilogue d := by simp only [epilogue,b,f]
    rw [stages,stages,sel,recp,off,head,hp,pub,last]
    by_cases need : needsHeap d.q
    · rw [if_pos need,if_pos (hn.mpr need)]
    · rw [if_neg need,if_neg (mt hn.mp need)]
  · simp only [lookupTrace,AllocSlot.RISCV64.publicTrace,AllocSlot.RISCV64.loopTrace,AllocSlot.stride,
      layout.1,layout.2.1,layout.2.2,b,st,f,o]
  · rw [show c.alloc = d.alloc by simp only [Call.alloc,b,st,f,heap]]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe e,AllocSlot.RISCV64.equal,HeapAlloc.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,AllocSlot.RISCV64.equal.timing,
    HeapAlloc.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound e run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩





end Libp2p.ConnNew.RISCV64
