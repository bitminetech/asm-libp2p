import Proofs.PeerEvictRISCV64Unique
import Proofs.PeerEvictRISCV64Safety

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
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
    ∃ v, Run c p s v ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
      v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
      v.regs.get? .x10 = some 0#64 ∧ v.mem = (expected c p s).mem ∧
      mappedBytes (p.view v) c.output 8 = result c.q ∧ Footprint c p s v ∧ Safe c ∧
      (events c).length ≤ 13*c.q.count + 6*c.q.row.count + 32 := by
  obtain ⟨u,w,pre,inner,ready⟩ := invoke e
  obtain ⟨v,post,stable,pc,sp,ra,status,mem⟩ := finish e ready
  refine ⟨v,⟨u,w,pre,inner,ready.live.pc,post⟩,stable,pc,sp,ra,status,mem.trans ready.mem,?_,?_,
    safe e ready,bound ready⟩
  · simpa only [Placement.view,mem] using output e ready
  · unfold Footprint; rw [mem]; exact footprint e ready

theorem publicTrace : PublicTraceClaim := by
  intro c p s t es et
  obtain ⟨x,left,_,_,_,_,_,_,a,_⟩ := verified es
  obtain ⟨y,right,_,_,_,_,_,_,b,_⟩ := verified et
  refine ⟨x,y,left,right,?_⟩
  intro u v first second
  rw [unique first left,unique second right,a,b]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,_,frame,safety,_⟩ := verified e
    exact ⟨_,run,frame,safety⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,stable,pc,sp,ra,_,mods,_⟩ := verified e
    exact ⟨_,run,stable,pc,sp,ra,mods⟩
  refine ⟨?_,⟨?_,PeerRelease.RISCV64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨v,run,stable,pc,sp,ra,status,mods,value,_,_,limit⟩ := verified e
  · exact ⟨v,run,status,value,optimal c.q 0,mods⟩
  · exact ⟨v,run,stable,pc,sp,ra⟩
  · exact ⟨v,run,limit,fun _ other => unique other run⟩
  · exact ⟨v,run,status,value,mods⟩

end Libp2p.PeerEvict.RISCV64
