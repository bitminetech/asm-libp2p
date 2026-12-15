import Proofs.TopicGetScanRISCV64Safe
import Proofs.OnTopicParamsRISCV64Determinism
import Proofs.OnTopicParamsRISCV64Safe
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem safe (e : Boundary c p s) : Safe c := by
  refine ⟨TopicGet.Scan.RISCV64.accesses e.scan,?_⟩
  change ∀ o ∈ events c, allowed c o
  rw [events,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨by simp [startTrace,allowed,event],?_⟩,?_⟩
  · split
    · rw [List.forall_mem_append]
      exact ⟨by simp [missTrace,allowed,event],walkSafe 0 _ (by simp)⟩
    · rename_i h
      have hi := present e h
      rw [List.forall_mem_append,List.forall_mem_append]
      refine ⟨?_,copiesSafe hi 38 17 rfl,by simp [tailTrace,allowed,event]⟩
      simp [updateTrace,allowed,event]
      all_goals exact .inr (.inr ⟨_,hi,.inr (.inl rfl)⟩)
  · simp [finishTrace,allowed,event]
    exact .inr (.inl rfl)

theorem bound (c : Call) :
    (searchEvents c).length + (events c).length ≤ (8*c.q.count+17)*c.q.entries.length+400 := by
  have h := TopicGet.Scan.RISCV64.searchBound c.start c.state c.key c.q.toRequest
  change (searchEvents c).length ≤ _ at h
  have w := walkLength c (c.row 0) c.q.entries
  unfold events
  split <;> simp [startTrace,missTrace,finishTrace,updateTrace,copyLength,tailTrace,Nat.add_mul] at * <;> omega

theorem publicTrace : PublicTraceClaim := by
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
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · exact ⟨t,run,val,outcome (q:=c.q) e.scan.valid,eq⟩
  · exact ⟨t,run,st,pc,st.registers .x2 rfl,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.OnTopicParams.RISCV64
