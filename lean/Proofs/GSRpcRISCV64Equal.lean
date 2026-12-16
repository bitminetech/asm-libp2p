import Proofs.GSRpcLimits
import Proofs.GSRpcRISCV64Safety
import Proofs.GSRpcRISCV64Before
import Proofs.GSRpcRISCV64Finish
import Proofs.GSRpcRISCV64Unique
noncomputable section
namespace Libp2p.GSRpc.RISCV64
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



theorem verified (e : Boundary c p s) :
    ∃ t, Run c p s t ∧ Stable p s t ∧ t.regs.get? .PC = some c.caller ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧
      t.regs.get? .x10 = some 0#64 ∧ t.mem = (result c p s).mem ∧ Footprint c p s t := by
  obtain ⟨u,prePath,h⟩ := beforeRun e
  obtain ⟨v,call,ret⟩ := invest e h
  obtain ⟨w,phase,ready⟩ := choose e ret
  obtain ⟨z,ep,st,pc,sp,ra,status,mods⟩ := finish e ready
  exact ⟨z,⟨u,v,prePath,⟨boundary e h,call⟩,phase.append ep⟩,st,pc,sp,ra,status,mods,
    (finalDelta e).same mods⟩

theorem bound (e : Boundary c p s) : (events c).length ≤ 3000 := by
  have callee : (GSAlloc.RISCV64.events c.leaf).length ≤ 2600 := GSAlloc.RISCV64.bound e.valid.heap
  have a := stepsBound (innerRound c) (by simp [innerRound]) (code c.q.length).length
  have d := stepsBound (outerRound c) (by simp [outerRound]) (code (body c.q)).length
  have h := writesBound (outerMore c) (outerLast c) (by intro; simp [outerMore])
    (by intro; simp [outerLast]) c.origin (code (body c.q)).length
  have j := writesBound (innerMore c) (innerLast c) (by intro; simp [innerMore])
    (by intro; simp [innerLast]) (keyAt c+1) (code c.q.length).length
  have len := codeLimit c.q.length
  have len' := codeLimit (body c.q)
  unfold events before afterCall
  split <;> simp only [writePhase,prepareWrite,writeKey,finishBytes,initial,saveBody,reserve,
    checkChunk,exitPhase,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem publicTrace : PublicTraceClaim := by
  intro c p s t es et
  obtain ⟨a,left,_,_,_,_,sx,_⟩ := verified es
  obtain ⟨b,right,_,_,_,_,tx,_⟩ := verified et
  refine ⟨a,b,left,right,?_⟩
  intro u v hu hv
  rw [unique hu left,unique hv right,sx,tx]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨_,run,_,_,_,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,safe e⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨_,run,h,pc,sp,ra,_,m,_⟩ := verified e
    exact ⟨_,run,h,pc,sp,ra,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro c p s e
    obtain ⟨t,run,h,pc,sp,ra,status,m,_⟩ := verified e
  · exact ⟨t,run,status,outcome e.valid,m⟩
  · exact ⟨t,run,h,pc,sp,ra⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,m⟩

end Libp2p.GSRpc.RISCV64
