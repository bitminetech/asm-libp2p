import Proofs.SeenExpireRISCV64Loop
import Proofs.SeenExpireRISCV64Unique
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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



theorem tracePublic : PublicTraceClaim := by
  intro c p s t l r
  obtain ⟨a,x,⟨_,_,_,_,vx,_⟩,_⟩ := verified l
  obtain ⟨b,y,⟨_,_,_,_,vy,_⟩,_⟩ := verified r
  refine ⟨_,_,x,y,?_⟩
  intro u v g h
  rw [unique g x,unique h y,vx,vy]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,ft,safe,_⟩ := verified e
    exact ⟨t,run,ft,safe⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨st,pc,sp,ra,_,eq⟩,_⟩ := verified e
    exact ⟨t,run,st,pc,sp.trans e.stackPtr.symm,ra,eq⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,SeenDropTail.RISCV64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,⟨st,pc,sp,ra,val,eq⟩,_,_,bound⟩ := verified e
  · refine ⟨t,run,val,?_,eq⟩
    intro empty
    rw [eq,result,empty,finish,reference]
  · exact ⟨t,run,st,pc,sp.trans e.stackPtr.symm,ra⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,val,eq⟩

end Libp2p.SeenExpire.RISCV64
