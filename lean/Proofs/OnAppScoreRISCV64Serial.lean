import Proofs.OnAppScoreRISCV64Return

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

open VarintLength.RISCV64 (patchWord patchWord_mem_congr)
open MplexHeader.RISCV64 (mapped_outside_word)
theorem Resumed.select {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Resumed c p s t) :
    ∃ u, Prefix c p s (selection c p s) t u ∧ Active c p s u 13 ∧
      u.mem = (writeScore c p s t).mem := by
  by_cases miss : c.score p s = 0#64
  · obtain ⟨v, steps, current, _, memory⟩ := a.dispatch b true (by simp [miss])
    rw [selection,writeScore,if_pos miss,if_pos miss]
    exact ⟨v,steps,current,memory⟩
  · obtain ⟨v, steps, current, offset, memory⟩ := a.dispatch b false (by simp [miss])
    have same : p.view v = p.view t := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view,memory]
    obtain ⟨u, tail, active, result⟩ := update_path b miss current offset
      (by rw [same]; exact a.savedNode) (by rw [same]; exact a.savedInput)
      (a.outside.trans (.same memory))
    rw [selection,writeScore,if_neg miss,if_neg miss]
    exact ⟨u,steps.append tail,active,result.trans (patchWord_mem_congr _ _ _ _ memory)⟩

theorem keep_return {c : Call} {p : Mapping} {s t : Machine} (b : Boundary c p s) :
    mappedBytes (p.view (writeScore c p s t)) (c.frame + 24#64) 8 =
      mappedBytes (p.view t) (c.frame + 24#64) 8 := by
  unfold writeScore
  split
  · rfl
  · rename_i hit
    apply mapped_outside_word
    intro i hi j hj
    rw [← b.contiguous _ (.inr ⟨hit,rfl⟩) j hj]
    obtain ⟨off,fit,_,eq⟩ := hit_bounds b hit
    rw [eq]
    exact b.stackState _ (stack_span b.stackValid (frame_word c 3) i hi) _
      (byte_span _ b.stateValid off 8 fit j hj)

theorem suffix {c : Call} {p : Mapping} {s t : Machine}
    (b : Boundary c p s) (a : Resumed c p s t) :
    ∃ u, Prefix c p s (selection c p s ++ [13,14,15,16]) t u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x1 = some c.caller ∧
      u.regs.get? .x2 = some c.sp ∧ u.regs.get? .x10 = some 0#64 ∧
      u.mem = (writeScore c p s t).mem := by
  obtain ⟨v, steps, active, memory⟩ := a.select b
  let m := advanceRegister c.base 13 v .x10 0#64
  obtain ⟨zero, next⟩ := active.addi (j := 14) b (r 0) (r 10) .x10 id 0 0 rfl
    (fun _ _ => rfl) write_x10 (by decide) (by decide) rfl rfl rfl
  have view : p.view m = p.view (writeScore c p s t) := by
    change p.view v = _
    simp only [Discv5.RISCV64.LinuxRAM.Placement.view,memory]
  have link : mappedBytes (p.view m) (c.frame + 24#64) 8 = c.caller := by
    rw [view, keep_return b]; exact a.savedLink
  have status : m.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u, tail, st, pc, ra, sp, ok, mem⟩ := epilogue b next link status
  exact ⟨u,steps.append (.cons zero tail),st,pc,ra,sp,ok,mem.trans memory⟩

end Libp2p.OnAppScore.RISCV64
