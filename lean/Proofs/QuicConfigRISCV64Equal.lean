import Proofs.QuicConfigRISCV64Blocks0
import Proofs.QuicConfigRISCV64Blocks1
import Proofs.QuicConfigRISCV64Blocks2
import Proofs.QuicConfigRISCV64Blocks3
import Proofs.QuicConfigRISCV64Blocks4
import Proofs.QuicConfigRISCV64Blocks5
noncomputable section
namespace Libp2p.QuicConfig.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem safe (c : Call) : Safe c := by
  intro o ho a n data
  simp only [events,List.mem_cons,List.not_mem_nil,or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [event,Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at data
  all_goals obtain ⟨rfl,rfl⟩ := data
  · exact ⟨rfl,.inr ⟨0,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨1,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨8,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨2,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨16,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨3,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨24,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨4,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨32,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨5,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨40,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨6,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨88,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨7,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨96,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨8,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨712,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨9,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨720,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨10,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨184,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨11,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨728,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨12,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨736,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨13,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨744,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨14,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨752,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨15,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨768,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨16,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨704,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨17,by decide,rfl⟩⟩
  · exact ⟨rfl,.inl ⟨760,by decide,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨18,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨19,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨20,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨21,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨22,by decide,rfl⟩⟩
  · exact ⟨rfl,.inr ⟨23,by decide,rfl⟩⟩

theorem bound (c : Call) : (events c).length ≤ 50 := by simp [events]

theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t 0 (result c p s) := by
  have h0 : Ready c p s s 0 0 :=
    ⟨⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩,e.statePtr,e.outPtr,rfl⟩
  obtain ⟨_,r0,h1⟩ := group0 e h0
  obtain ⟨_,r1,h2⟩ := group1 e h1
  obtain ⟨_,r2,h3⟩ := group2 e h2
  obtain ⟨_,r3,h4⟩ := group3 e h3
  obtain ⟨_,r4,h5⟩ := group4 e h4
  obtain ⟨_,r5,h6⟩ := group5 e h5
  obtain ⟨_,r6,h7⟩ := group6 e h6
  obtain ⟨_,r7,h8⟩ := group7 e h7
  obtain ⟨_,r8,h9⟩ := group8 e h8
  obtain ⟨_,r9,h10⟩ := group9 e h9
  obtain ⟨_,r10,h11⟩ := group10 e h10
  obtain ⟨_,r11,h12⟩ := group11 e h11
  obtain ⟨_,r12,h13⟩ := group12 e h12
  obtain ⟨_,r13,h14⟩ := group13 e h13
  obtain ⟨_,r14,h15⟩ := group14 e h14
  obtain ⟨_,r15,h16⟩ := group15 e h15
  obtain ⟨_,r16,h17⟩ := group16 e h16
  obtain ⟨_,r17,h18⟩ := group17 e h17
  obtain ⟨_,r18,h19⟩ := group18 e h18
  obtain ⟨_,r19,h20⟩ := group19 e h19
  obtain ⟨_,r20,h21⟩ := group20 e h20
  obtain ⟨_,r21,h22⟩ := group21 e h21
  obtain ⟨_,r22,h23⟩ := group22 e h22
  obtain ⟨_,r23,h24⟩ := group23 e h23
  obtain ⟨_,ret,f⟩ := success e h24.live h24.mem
  exact ⟨_,
    r0.append (r1.append (r2.append (r3.append (r4.append (
    r5.append (r6.append (r7.append (r8.append (r9.append (
    r10.append (r11.append (r12.append (r13.append (r14.append (
    r15.append (r16.append (r17.append (r18.append (r19.append (
    r20.append (r21.append (r22.append (r23.append (ret)))))))))))))))))))))))),f⟩

theorem publicTrace : PublicTraceClaim := by
  intro c d p s t es et b a o
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,b,a,o]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,_,_,eq⟩ := verified e
    refine ⟨t,run,?_,safe c⟩
    unfold Footprint
    rw [eq]
    exact memory e 24 (by decide)
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,st,pc,_,eq⟩ := verified e
    exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,st,pc,val,eq⟩ := verified e
  · exact ⟨t,run,val,outcome e.valid,eq⟩
  · exact ⟨t,run,st,pc,(st.registers .x2 rfl).trans e.stackPtr,(st.registers .x1 rfl).trans e.returnPtr⟩
  · exact ⟨t,run,bound c,fun _ other => segment_unique other run rfl⟩
  · exact ⟨t,run,val,eq⟩



end Libp2p.QuicConfig.RISCV64
