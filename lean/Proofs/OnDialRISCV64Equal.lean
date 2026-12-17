import Proofs.OnDialRISCV64Timing
import Proofs.OnDialRISCV64Bound
noncomputable section
namespace Libp2p.OnDial.RISCV64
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
  intro c d p s t es et b st a o clock sp count size mode len layout sl heap free
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  have f : c.frame = d.frame := by rw [Call.frame,Call.frame,sp]
  have qu : ConnNew.quic c.q.allocation = ConnNew.quic d.q.allocation := by
    simp only [ConnNew.quic,es.valid.outbound,et.valid.outbound,flags,mode]
  have rx : ConnNew.rx c.q.allocation = ConnNew.rx d.q.allocation := by
    rw [ConnNew.rx,ConnNew.rx,heap]
  have off : offset c.q = offset d.q := by
    rw [offset,offset,ConnNew.offset,ConnNew.offset,qu,rx,sl]
  have rem : room c.q = room d.q := by rw [room,room,size,count]
  have rowEq : c.row = d.row := by rw [Call.row,Call.row,row,row,st,off]
  have dst : c.dest = d.dest := by rw [Call.dest,Call.dest,cursor,cursor,o,count]
  have lc := left
  obtain ⟨_,_,_,_,_,ac,_⟩ := lc
  have rd := right
  obtain ⟨_,_,_,_,_,ad,_⟩ := rd
  obtain ⟨_,_,_,_,stages,lookup,buffer⟩ := ConnNew.RISCV64.publicTrace _ _ _ _ _ ac ad
    (congrArg (·+55936) b) st (congrArg (·+40) f) (congrArg (·+56) f) f layout sl qu heap
  refine ⟨x,y,left,right,?_,stages,lookup,buffer,?_,?_,?_⟩
  · simp only [startPath,b,f,clock,a]
  · have sameCopy (k : Nat) : copying c k = copying d k := by
      induction k with
      | zero => simp only [copying,b]
      | succ k ih => simp only [copying,loopPath,ih,b,a,rowEq]
    rw [postPath,postPath,off,rem,mode,len,sameCopy]
    simp only [resumePath,smallPath,failurePath,copyPath,checkPath,tcpPath,quicPath,undoPath,dialPath,b,f,a,o,st,rowEq,dst]
  · have same : drop c.q ↔ drop d.q := by rw [drop,drop,rem,off,mode]
    unfold releaseTrace
    by_cases fail : drop c.q
    · rw [if_pos fail,if_pos (same.mp fail)]
      rw [show c.free = d.free by simp only [Call.free,b,st,f,free fail]]
    rw [if_neg fail,if_neg (mt same.mpr fail)]
  · simp only [exitPath,b,f]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe e run,ConnNew.RISCV64.equal,ConnFree.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,ConnNew.RISCV64.equal.timing,
    ConnFree.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩





end Libp2p.OnDial.RISCV64
