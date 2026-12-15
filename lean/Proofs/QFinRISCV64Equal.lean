import Proofs.QFinRISCV64Safe
import Proofs.QFinRISCV64Outside
import Proofs.QFinRISCV64Unmapped
import Proofs.QFinRISCV64Dead
import Proofs.QFinRISCV64Stale
noncomputable section
namespace Libp2p.QFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem unique (x : Run c s t) (y : Run c s u) : t = u := by
  obtain ⟨v,x,hx⟩ := x
  obtain ⟨w,y,hy⟩ := y
  have same := segment_unique x y rfl
  subst w
  by_cases h : hit c.q
  · rw [if_pos h] at hx hy
    exact QFinNotify.RISCV64.segment_unique hx hy rfl
  rw [if_neg h] at hx hy
  exact hx.trans hy.symm

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) := by
  by_cases h : hit c.q
  · obtain ⟨v,first,ready⟩ := found e h.1 h.2.1 h.2.2.1 h.2.2.2
    obtain ⟨t,run,st,pc,rv,mem⟩ := QFinNotify.RISCV64.verified (e.notify h v ready)
    refine ⟨t,⟨v,?_,?_⟩,ready.1.trans ?_,pc,?_,mem.trans (composed h ready.2.1)⟩
    · simpa [visits,route,h.1,h.2.1,h.2.2.1,h.2.2.2] using first
    · rw [if_pos h]; exact run
    · exact ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩
    · rw [status,selection,if_pos h,if_neg (nonzero h)]
      exact rv
  have miss : ∃ t, Segment c.base c.caller s (visits c) t ∧ Final c p s t 0 s := by
    by_cases hi : hasKey c.q
    case neg =>
      obtain ⟨_,first,l,m⟩ := outside e hi
      obtain ⟨_,exit,out⟩ := success e l m
      exact ⟨_,by simpa [visits,route,hi] using first.append exit,out⟩
    by_cases hm : mapped c.q
    case neg =>
      obtain ⟨_,first,l,m⟩ := unmapped e hi hm
      obtain ⟨_,exit,out⟩ := success e l m
      exact ⟨_,by simpa [visits,route,hi,hm] using first.append exit,out⟩
    by_cases hl : live c.q
    case neg =>
      obtain ⟨_,first,l,m⟩ := dead e hi hm hl
      obtain ⟨_,exit,out⟩ := success e l m
      exact ⟨_,by simpa [visits,route,hi,hm,hl] using first.append exit,out⟩
    have hs : ¬same c.q := fun hs => h ⟨hi,hm,hl,hs⟩
    obtain ⟨_,first,l,m⟩ := stale e hi hm hl hs
    obtain ⟨_,exit,out⟩ := success e l m
    exact ⟨_,by simpa [visits,route,hi,hm,hl,hs] using first.append exit,out⟩
  obtain ⟨t,seg,out⟩ := miss
  refine ⟨t,⟨t,seg,by rw [if_neg h]⟩,?_⟩
  simpa [result,status,reference,selection,h] using out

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
    refine ⟨t,run,?_,safe c⟩
    unfold Footprint
    rw [eq]
    exact footprint e
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,st,pc,_,eq⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · exact ⟨t,run,val,outcome c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.QFin.RISCV64
