import Proofs.StreamRemoteFinRISCV64Start
import Proofs.StreamRemoteFinRISCV64Kind
import Proofs.StreamRemoteFinRISCV64Reported
import Proofs.StreamRemoteFinRISCV64Room
import Proofs.StreamRemoteFinRISCV64Emit
import Proofs.StreamRemoteFinRISCV64Store
import Proofs.StreamRemoteFinRISCV64Finish
import Proofs.StreamRemoteFinRISCV64Safe
noncomputable section
namespace Libp2p.StreamRemoteFin.RISCV64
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



theorem mark (e : Boundary c p s) (hc : ¬closed c.q) :
    ∃ u, Segment c.base c.caller s ([event c.base 0 (some (c.state+24,8)),event c.base 1,event c.base 2,event c.base 3,event c.base 4,event c.base 5] ++
       if sent c.q then [event c.base 6] else []) u ∧ Ready c p s u 7 (marked c.q) s := by
  obtain ⟨_,first,init⟩ := fresh e hc
  by_cases hs : sent c.q
  · obtain ⟨_,next,ready⟩ := sentPath e init hs
    obtain ⟨_,last,d⟩ := dead e ready hs
    rw [if_pos hs]
    exact ⟨_,(first.append next).append last,d⟩
  obtain ⟨_,next,ready⟩ := pending e init hs
  rw [if_neg hs,List.append_nil]
  exact ⟨_,first.append next,ready⟩

theorem finish (e : Boundary c p s) {m : Machine} (d : Ready c p s t 31 (updated c.q) m) :
    ∃ u, Segment c.base c.caller t [event c.base 31 (some (c.state+24,8)),event c.base 32,event c.base 33] u ∧
      Final c p s u 0 (storeWord p m (c.state+24) (updated c.q)) := by
  obtain ⟨_,write,h⟩ := commit e d
  obtain ⟨_,ret,out⟩ := success e h.live h.mem
  exact ⟨_,write.append ret,out⟩

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t (status c.q) (result c p s) := by
  by_cases hc : closed c.q
  · obtain ⟨_,first,d⟩ := dup e hc
    obtain ⟨_,ret,out⟩ := success e d.live d.mem
    simp only [Run,events,route,hc,if_true,status,result,reference]
    exact ⟨_,first.append ret,out⟩
  obtain ⟨_,first,d⟩ := mark e hc
  by_cases ha : c.q.kind = 3#64
  · obtain ⟨_,kind,k⟩ := app e d ha
    by_cases hr : reported c.q
    · obtain ⟨_,seen,r⟩ := visible e k ha hr
      by_cases hf : fits c.q
      · obtain ⟨_,cap,b,x,y,w⟩ := roomPath e r hf
        obtain ⟨_,emitPath,f⟩ := emit e b hf x y w
        obtain ⟨_,exit,out⟩ := finish e f
        refine ⟨_,?_,by simpa [statusEq,result,reference,needEOF,hc,ha,hr,hf] using out⟩
        by_cases hs : sent c.q <;> simpa [Run,events,route,hc,ha,hr,hf,hs] using
          (((((first.append kind).append seen).append cap).append emitPath).append exit)
      obtain ⟨_,cap,b⟩ := small e r hf
      obtain ⟨_,exit,out⟩ := failure e b.live b.mem
      refine ⟨_,?_,by simpa [statusEq,result,reference,needEOF,hc,ha,hr,hf] using out⟩
      by_cases hs : sent c.q <;> simpa [Run,events,route,hc,ha,hr,hf,hs] using
        ((((first.append kind).append seen).append cap).append exit)
    obtain ⟨_,seen,r⟩ := hidden e k ha hr
    obtain ⟨_,exit,out⟩ := finish e r
    refine ⟨_,?_,by simpa [statusEq,result,reference,needEOF,hc,ha,hr] using out⟩
    by_cases hs : sent c.q <;> simpa [Run,events,route,hc,ha,hr,hs] using
      (((first.append kind).append seen).append exit)
  obtain ⟨_,kind,k,field⟩ := other e d ha
  by_cases hm : mirror c.q
  · obtain ⟨_,test,r⟩ := both e k hm field
    obtain ⟨_,update,b⟩ := localFin e r hm
    obtain ⟨_,exit,out⟩ := finish e b
    refine ⟨_,?_,by simpa [statusEq,result,reference,needEOF,hc,ha] using out⟩
    by_cases hs : sent c.q <;> simpa [Run,events,route,hc,ha,hm,hs] using
      ((((first.append kind).append test).append update).append exit)
  obtain ⟨_,test,r⟩ := ignore e k hm field
  obtain ⟨_,exit,out⟩ := finish e r
  refine ⟨_,?_,by simpa [statusEq,result,reference,needEOF,hc,ha] using out⟩
  by_cases hs : sent c.q <;> simpa [Run,events,route,hc,ha,hm,hs] using
    (((first.append kind).append test).append exit)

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

end Libp2p.StreamRemoteFin.RISCV64
