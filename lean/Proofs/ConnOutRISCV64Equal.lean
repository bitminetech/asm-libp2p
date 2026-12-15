import Proofs.ConnOutRISCV64Trace

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some (status c.q) ∧ t.mem = (expected c p s).mem ∧ Delta p (changed c) s t := by
  obtain ⟨a,start,m⟩ := setup e
  have ms := msBoundary e m
  obtain ⟨u,enc,fr⟩ := encode e m ms
  obtain ⟨d,mid,n⟩ := betweenCalls e fr
  have ns := noiseBoundary e n
  obtain ⟨v,res,r⟩ := invokeNoise e n
  obtain ⟨w,loop,next⟩ := fill e r
  obtain ⟨t,ret,stable,pc,sp,ra,code,mem⟩ := finish e next
  have tail : Segment c.base c.caller v (afterCall c) t := loop.append ret
  have exactMem := mem.trans next.mem
  exact ⟨t,⟨a,u,d,v,start,ms,enc,mid,ns,res,tail⟩,stable,pc,sp,ra,code,exactMem,
    allEdits e (next.diff.same exactMem)⟩

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t es et same base conn src slice stack
  obtain ⟨x,left,_⟩ := verified es
  obtain ⟨y,right,_⟩ := verified et
  exact ⟨x,y,left,right,path es et same base conn src slice stack⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,diff⟩ := verified e
    exact ⟨_,run,footprint diff,safe e⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,stable,pc,sp,ra,_,mods,_⟩ := verified e
    exact ⟨_,run,stable,pc,sp,ra,mods⟩
  refine ⟨?_,⟨?_,MsPut.RISCV64.equal,NoiseOut.RISCV64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,stable,pc,sp,ra,code,mods,diff⟩ := verified e
  · refine ⟨t,run,code,mods,?_,?_⟩
    · intro f
      obtain ⟨next,rs,valid,new,_⟩ := NoiseOut.offsetAndLength c.q.lengths c.q.transport (wire c.q).length
        e.valid.2 (by rw [(size e.valid).1];exact f)
      exact ⟨success e.valid f,next,rs,valid,new⟩
    · intro f
      refine ⟨full e.valid f,fun a ha => diff.view ?_⟩
      rintro x (h|h)
      · exact Ne.symm (e.privateStack _ h _ ha)
      · exact (f h.1).elim
  · exact ⟨t,run,stable,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,code,mods,stable.effects⟩

end Libp2p.ConnOut.RISCV64
