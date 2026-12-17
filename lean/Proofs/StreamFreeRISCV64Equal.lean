import Proofs.StreamFreeRISCV64Timing
import Proofs.StreamFreeRISCV64Bound
noncomputable section
namespace Libp2p.StreamFree.RISCV64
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




theorem publicTrace : PublicTraceClaim := by
  intro c d p s t e f b st a sp q rpc props cn l r g
  obtain ⟨x,first,_⟩ := verified e
  obtain ⟨y,last,_⟩ := verified f
  exact ⟨x,y,first,last,by simp only [startPath,Call.frame,b,sp],
    by simp only [Call.queue,Call.frame,b,st,a,sp,q],
    by simp only [rpcPath,Call.frame,b,sp],
    by simp only [Call.rpc,Call.frame,b,st,a,sp,rpc],
    by simp only [propsPath,Call.frame,b,sp],
    by simp only [Call.props,Call.frame,b,st,a,sp,props],
    by simp only [postPath,restorePath,nextPath,ownerPath,gossipPath,exitPath,Call.frame,slot,
      b,st,a,sp,q,cn,l,r,g]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe e run,StreamReset.RISCV64.equal,HeapFree.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨timing,StreamReset.RISCV64.equal.timing,
    HeapFree.RISCV64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound run,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩





end Libp2p.StreamFree.RISCV64
