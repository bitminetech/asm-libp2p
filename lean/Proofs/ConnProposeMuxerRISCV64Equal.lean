import Proofs.ConnProposeMuxerRISCV64Shortbuffer
import Proofs.ConnProposeMuxerRISCV64Prefix01
import Proofs.ConnProposeMuxerRISCV64Prefix10
import Proofs.ConnProposeMuxerRISCV64Prefix11
import Proofs.ConnProposeMuxerRISCV64Loop
import Proofs.ConnProposeMuxerRISCV64Finish
import Proofs.ConnProposeMuxerRISCV64Safe
noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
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


theorem beginCopy (e : Boundary c p s) (hf : fits c.q) :
    ∃ u, Segment c.base c.caller s ([event c.base 0 (some (c.state+152,8)), event c.base 1, event c.base 2] ++ select c ++ prepare c) u ∧
      Loop c p s u (booked c p s) 0 := by
  by_cases y : yamux c.q
  · by_cases m : mplex c.q
    · exact prefix11 e hf y m
    exact prefix10 e hf y m
  exact prefix01 e hf y ((outcome c.q).2.2.2.mpr (.inl y))

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) ∧ Footprint c p s t := by
  by_cases f : fits c.q
  · obtain ⟨v,first,h⟩ := beginCopy e f
    obtain ⟨w,loop,done⟩ := copyLoop e f h 34 rfl
    obtain ⟨u,ret,out⟩ := success e done.live done.mem
    refine ⟨u,?_,?_,done.diff.same out.2.2.2⟩
    · simpa only [Run,events,if_pos f,List.append_assoc] using ((first.append loop).append ret)
    · rw [status,if_pos f,result,reference,if_pos f,length]
      exact out
  obtain ⟨v,first,h,mem⟩ := shortBuffer e f
  obtain ⟨u,ret,out⟩ := failure e h mem
  refine ⟨u,?_,?_,?_⟩
  · rw [Run,events,if_neg f]
    exact first.append ret
  · rw [status,if_neg f,result,reference,if_neg f]
    exact out
  · intro a _
    rw [out.2.2.2]

theorem publicTrace : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,⟨_,_,vx,_⟩,_⟩ := verified l
  obtain ⟨b,y,⟨_,_,vy,_⟩,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [segment_unique g x rfl,segment_unique h y rfl,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,foot⟩ := verified e
    exact ⟨t,run,foot,safe c⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,_,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,val,eq⟩,_⟩ := verified e
  · exact ⟨t,run,val,outcome c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.ConnProposeMuxer.RISCV64
