import Proofs.ConnSendCloseRISCV64Start
import Proofs.ConnSendCloseRISCV64Room
import Proofs.ConnSendCloseRISCV64Emit
import Proofs.ConnSendCloseRISCV64Store
import Proofs.ConnSendCloseRISCV64Finish
import Proofs.ConnSendCloseRISCV64Safe
noncomputable section
namespace Libp2p.ConnSendClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem finish (e : Boundary c p s) {m : Machine} (d : Ready c p s t 21 (updated c.q) m) :
    ∃ u, Segment c.base c.caller t [event c.base 21 (some (c.state+8,8)),event c.base 22,event c.base 23] u ∧
      Final c p s u 0 (storeWord p m (c.state+8) (updated c.q)) := by
  obtain ⟨_,write,h⟩ := commit e d
  obtain ⟨_,ret,out⟩ := success e h.live h.mem
  exact ⟨_,write.append ret,out⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) := by
  by_cases hc : quic c.q
  · obtain ⟨_,first,d⟩ := isQuic e hc
    obtain ⟨_,waitCall,r⟩ := deferClose e d (by simp [updated,hc])
    obtain ⟨_,exit,out⟩ := finish e r
    simp only [Run,events,route,hc,if_true,status,result,reference]
    exact ⟨_,(first.append waitCall).append exit,out⟩
  obtain ⟨_,first,d⟩ := isTcp e hc
  by_cases hf : fits c.q
  · obtain ⟨_,cap,b,x,y,w⟩ := roomPath e d hf
    obtain ⟨_,emitPath,f⟩ := emit e b hc hf x y w
    obtain ⟨_,exit,out⟩ := finish e f
    simp only [Run,events,route,if_neg hc,if_pos hf,status,result,reference]
    exact ⟨_,((first.append cap).append emitPath).append exit,out⟩
  obtain ⟨_,cap,b⟩ := small e d hf
  obtain ⟨_,waitCall,r⟩ := deferClose e b (by simp [updated,hc,hf])
  obtain ⟨_,exit,out⟩ := finish e r
  simp only [Run,events,route,if_neg hc,if_neg hf,status,result,reference]
  exact ⟨_,((first.append cap).append waitCall).append exit,out⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,_,_,vx,_⟩ := verified l
  obtain ⟨b,y,_,_,vy,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [segment_unique g x rfl,segment_unique h y rfl,vx,vy]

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
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · exact ⟨t,run,val,outcome c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩


end Libp2p.ConnSendClose.RISCV64
