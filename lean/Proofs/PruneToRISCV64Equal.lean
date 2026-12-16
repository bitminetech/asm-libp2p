import Proofs.PruneToRISCV64Conclude
import Proofs.PruneToRISCV64Finish
import Proofs.PruneToRISCV64Middle
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t ∧ Safe c := by
  obtain ⟨x,calculateRun,h⟩ := compute e
  obtain ⟨a,updateRun,st0,joinedMem,stack0,converter⟩ := transfer e h
  obtain ⟨b,conv,l37,stack1,convMem⟩ := convertRun e st0 joinedMem stack0 converter
  obtain ⟨y,prepareRun,stable,mem,entry⟩ := sendRun e l37 stack1 convMem
  obtain ⟨z,mid,hz,pc,sp,_,status,output,foot⟩ := GSSendPrune.RISCV64.verified entry
  have st : Stable p s z :=
    stable.trans ⟨hz.registers,hz.tags,hz.effects,hz.cycles,hz.choices,hz.ordinary⟩
  have tail : Delta p (scratch c) (spills c p s) z :=
    ((changed e).same mem).chain (show Delta p c.prune.full y z from foot) (fun _ => Or.inl)
  have delta := (savedDelta e).chain tail (inside e)
  have live : Live c p s z 40 := ⟨st,keepImage e delta (fun _ h => h),pc⟩
  have link := savedLink e tail
  obtain ⟨u,last,hu,ret,stack,ra,zero,same⟩ := pop e live sp status link
  exact ⟨u,⟨a,b,y,z,calculateRun.append updateRun,conv,prepareRun,mid,last⟩,hu,ret,stack,ra,zero,
    same.trans (output.trans (pruneEq c.prune p mem)),delta.same same,
    safe c (GSSendPrune.RISCV64.safe entry mid)⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t es et
  obtain ⟨a,left,_,_,_,_,sx,_⟩ := verified es
  obtain ⟨b,right,_,_,_,_,tx,_⟩ := verified et
  refine ⟨a,b,left,right,?_⟩
  intro u v hu hv
  rw [unique hu left,unique hv right,sx,tx]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot,hs⟩ := verified e
    exact ⟨_,run,foot,hs,BackoffSecs.RISCV64.equal,GSSendPrune.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,BackoffSecs.RISCV64.equal.timing,GSSendPrune.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound e.valid run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩


end Libp2p.PruneTo.RISCV64
