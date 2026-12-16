import Proofs.ScoreRejectedRISCV64Loop
import Proofs.ScoreRejectedRISCV64Unique
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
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
  intro c p q s t l r
  obtain ⟨es,a,x,_,vx,_,_,_,ce,_⟩ := verified l
  obtain ⟨fs,b,y,_,vy,_,_,_,cf,_⟩ := verified r
  cases ce.same cf
  refine ⟨es,a,b,x,y,?_⟩
  intro i j u v g h
  obtain ⟨rfl,rfl⟩ := unique g x
  obtain ⟨rfl,rfl⟩ := unique h y
  exact ⟨rfl,vx.1.trans vy.1.symm⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨es,t,run,_,_,ft,safe,traffic,_⟩ := verified e
    exact ⟨es,t,run,ft,safe,traffic⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨es,t,run,abi,value,_⟩ := verified e
    exact ⟨es,t,run,abi,value⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,
    ⟨by decide +kernel,ScoreInvalid.RISCV64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨es,t,run,abi,value,ft,_,_,_,bound⟩ := verified e
  · exact ⟨es,t,run,value⟩
  · exact ⟨es,t,run,abi⟩
  · exact ⟨es,t,run,bound,fun _ _ other => unique other run⟩
  exact ⟨es,t,run,value,ft⟩

end Libp2p.ScoreRejected.RISCV64
