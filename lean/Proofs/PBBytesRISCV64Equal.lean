import Proofs.PBBytesRISCV64Start
import Proofs.PBBytesRISCV64Loops
import Proofs.PBBytesRISCV64End
import Proofs.PBBytesRISCV64Load
import Proofs.PBBytesRISCV64Safe
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t 0 (result c p s) ∧ Footprint c p s t := by
  obtain ⟨dk,dv,dx,src⟩ := ranges c
  obtain ⟨f,init,hf,mf⟩ := runstartTrace e
  rw [wire_eq] at dk
  obtain ⟨u,_,key,hu,mu⟩ := encode0 e 10 c.q.key _ _ (allFit _) (by decide) hf dk
  rw [← wire_eq] at key hu mu
  obtain ⟨v,len,hv,mv⟩ := runload0 e hu
  rw [wire_eq] at dv
  obtain ⟨w,_,size,hw,mw⟩ := encode1 e 10 c.q.value _ _ (allFit _) (by decide) hv dv
  rw [← wire_eq] at size hw mw
  obtain ⟨x,load,hx,mx⟩ := runload1 e hw
  obtain ⟨y,payload,hy,my⟩ := copyBytes e c.q.bytes _ _ (countNear e.valid) hx src e.bytes dx
  have dist : address (body c) c.q.count - c.dst = word c.q.total := by
    simp only [body,keyEnd,address,Request.total,word,BitVec.ofNat_add,BitVec.add_assoc]
    bv_omega
  obtain ⟨t,tail,⟨stable,pc,zero,mem⟩,foot⟩ := runfinishTrace e hy dist
  refine ⟨t,((((((init.append key).append len).append size).append load).append payload).append tail),
    ⟨stable,pc,zero,?_⟩,foot⟩
  have one := mv.trans (mu.trans (emitEq p _ _ mf))
  have two := mx.trans (mw.trans (emitEq p _ _ one))
  have three := my.trans (emitEq p _ _ two)
  rw [mem,result,resultLayout,length_eq,ref_eq,emit_append,emit_append]
  apply storeEq
  simpa only [List.length_append,PBBytes.address,word,BitVec.ofNat_add,BitVec.add_assoc] using three

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t l r base req src dst output pub
  obtain ⟨a,x,⟨_,_,vx,_⟩,_⟩ := verified l
  obtain ⟨b,y,⟨_,_,vy,_⟩,_⟩ := verified r
  refine ⟨_,_,x,y,?_,?_⟩
  · obtain ⟨field,count,srcOff,dstOff⟩ := pub
    have h0 : more0 c = more0 d := by funext x; simp [more0,base]
    have h1 : last0 c = last0 d := by funext x; simp [last0,base]
    have h2 : more1 c = more1 d := by funext x; simp [more1,base]
    have h3 : last1 c = last1 d := by funext x; simp [last1,base]
    have h4 : copyStep c = copyStep d := by funext a x; simp [copyStep,base]
    simp only [events,startTrace,h0,h1,h2,h3,h4,load0,load1,finishTrace,body,keyEnd,
      Call.src,Call.dst,source,dest,Request.key,Request.value,base,req,src,dst,output,field,count,srcOff,dstOff]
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
  · exact ⟨t,run,val,length_eq c.q,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩


end Libp2p.PBBytes.RISCV64
