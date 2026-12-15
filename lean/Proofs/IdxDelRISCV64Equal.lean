import Proofs.IdxDelRISCV64Safe
import Proofs.IdxDelRISCV64Footprint
import Proofs.IdxDelRISCV64Unique
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem unique (h : Run c s t) (g : Run c s u) : t = u := segment_unique h g rfl

theorem bound (e : Boundary c p s) : (events c).length ≤ 1000*c.q.slots :=
  traceBound c.base c.state c.key c.table 0 e.valid

theorem tracePublic : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,_,_,vx,_⟩ := verified l
  obtain ⟨b,y,_,_,vy,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [unique g x,unique h y,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,_,_,eq⟩ := verified e
    refine ⟨t,run,?_,safe e⟩
    unfold Footprint
    rw [eq]
    exact footprint e
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,st,pc,_,eq⟩ := verified e
    exact ⟨t,run,st,pc,st.registers .x2 rfl,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · refine ⟨t,run,val,?_,eq⟩
    intro absent
    rw [eq,result,missing _ _ _ absent]
  · exact ⟨t,run,st,pc,st.registers .x2 rfl,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.IdxDel.RISCV64
