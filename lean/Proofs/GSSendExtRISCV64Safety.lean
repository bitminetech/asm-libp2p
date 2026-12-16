import Proofs.GSSendExtRISCV64Finish
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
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



theorem bound (run : Run c p s t) : (events c).length ≤ 4020 := by
  obtain ⟨_,_,_,m,_⟩ := run
  by_cases flag : c.q.enabled = 0 <;> simp only [Body,events,flag,↓reduceIte] at m ⊢
  · simp [initial,exitPhase]
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := m
  have first := GSRpc.RISCV64.bound entry
  by_cases skip : place c.q = 0 <;> simp only [Dispatch,skip,↓reduceIte] at rest ⊢
  · simp only [initial,reservePhase,checkPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
    omega
  obtain ⟨_,_,_,call⟩ := rest
  have last := GSPush.RISCV64.bound call
  simp only [initial,reservePhase,checkPhase,fillPhase,exitPhase,List.length_append,List.length_cons,List.length_nil]
  omega

theorem safe (e : Boundary c p s) (run : Run c p s t) : Safe c := by
  have f : c.allowed c.frame 8 := .inl ⟨rfl,.inl (.inl (.inl rfl))⟩
  have g : c.allowed (c.frame+8) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inl rfl)))⟩
  have h : c.allowed (c.frame+16) 8 := .inl ⟨rfl,.inl (.inl (.inr (.inr rfl)))⟩

  have b : c.allowed (c.input+8) 8 := .inl ⟨rfl,.inl (w8 c)⟩
  have d : c.allowed (c.input+16) 8 := .inl ⟨rfl,.inl (w16 c)⟩
  have l : c.allowed (c.input+24) 8 := .inl ⟨rfl,.inl (w24 c)⟩
  have r : c.allowed (c.input+40) 8 := .inl ⟨rfl,.inr rfl⟩
  have y : c.allowed (c.state+1216) 8 := .inl ⟨rfl,.inl (.inr (.inr ⟨1216,flagSlot e.valid,rfl⟩))⟩
  have by0 : c.allowed c.origin 1 := .inr ⟨rfl,0,by decide,by simp [address,word,GSRpc.word,GSAlloc.word]⟩
  have by1 : c.allowed (c.origin+1) 1 := .inr ⟨rfl,1,by decide,rfl⟩
  have by2 : c.allowed (c.origin+2) 1 := .inr ⟨rfl,2,by decide,rfl⟩
  have by3 : c.allowed (c.origin+3) 1 := .inr ⟨rfl,3,by decide,rfl⟩
  simp at g h b d l y r by1 by2 by3
  constructor
  · by_cases en : c.q.enabled = 0#64 <;> by_cases skip : place c.q = 0#64 <;>
      simp [localTrace,initial,exitPhase,reservePhase,checkPhase,fillPhase,event,
        en,skip,f,g,h,b,d,l,y,r,by0,by1,by2,by3]
  intro en
  obtain ⟨_,_,_,body,_⟩ := run
  rw [Body,if_neg en] at body
  obtain ⟨_,_,_,_,entry,_,_,rest⟩ := body
  refine ⟨GSRpc.RISCV64.safe entry,?_⟩
  intro nz
  rw [Dispatch,if_neg nz] at rest
  obtain ⟨_,_,bd,call⟩ := rest
  exact GSPush.RISCV64.safe bd call

end Libp2p.GSSendExt.RISCV64
