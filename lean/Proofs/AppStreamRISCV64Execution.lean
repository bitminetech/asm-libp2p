import Proofs.AppStreamRISCV64Filter
import Proofs.AppStreamRISCV64Output
import Proofs.AppStreamRISCV64Epilogue
import Proofs.AppStreamRISCV64Schedule

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open MplexHeader.RISCV64 (mapped_saved_word mapped_outside_word)
open ShellPollSet.RISCV64 (patchWord_outside)

theorem finish (b : Boundary c p s) (chosen : Selected c p s t) :
    ∃ final, Prefix c p (c.live p s) [18,19,20,21,22] t final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = c.result p s ∧ Outside p s final [c.wholeFrame, c.out] := by
  let value := c.result p s
  let m := storeAdvanced p c.base 18 t c.output value
  let n := advanceRegister c.base 19 m .x10 0#64
  have edge := outputStore b chosen.active chosen.saved.output chosen.result
  have a := chosen.active
  have live : Active c p s m 19 := by
    refine ⟨((a.stable.put .nextPC _ rfl).patch _ _ (b.ordinary c.output (.inr rfl))).put .PC _ rfl,
      ?_, (read_put _ _ _).trans (congrArg some (pc_next _ 18 19 rfl)), ?_⟩
    · exact (b.patchResult a.loaded value).memory rfl
    · exact (store_other p _ _ _ _ _ .x2 (by decide) (by decide)).trans a.stack
  have retained : mappedBytes (p.view n) (c.slot 24) 8 = c.caller := by
    refine Eq.trans (mapped_outside_word p t (p.physical c.output) value (c.slot 24) ?_) chosen.saved.returnPC
    intro i hi j hj eq
    apply b.frameOutput _ (b.frameSpan (slotWord c 3) i hi) _ (outSpan b.outValid j hj)
    rw [b.contiguous c.output (.inr rfl) j hj]
    exact eq
  obtain ⟨edge19, exitState⟩ := op19 b live
  obtain ⟨z, tail, stable, pc, link, sp, zero, memory⟩ := epilogue b exitState retained
    (advance_known c.base 19 m .x10 0#64 (by decide))
  refine ⟨z, .cons edge (.cons edge19 tail), stable, pc, link, sp, zero, ?_, ?_⟩
  · have same : p.view z = p.view n := by simp only [Discv5.RISCV64.LinuxRAM.Placement.view, memory]; rfl
    rw [same]
    exact mapped_saved_word p t c.output value (b.contiguous c.output (.inr rfl))
  · apply chosen.saved.outside.trans
    intro addr away
    rw [memory]
    refine patchWord_outside t (p.physical c.output) value addr ?_
    intro j hj eq
    apply away c.out (by simp)
    exact ⟨_, outSpan b.outValid j hj, (b.contiguous _ (.inr rfl) j hj).trans eq.symm⟩

omit placement inner in
theorem suffixEq (c : Call) (p : Mapping) (s : Machine) :
    suffixPath c p s = [6,7,8] ++ (selection c p s ++ [18,19,20,21,22]) := by
  simp only [suffixPath, selection, List.append_assoc]
  rfl

theorem traced_execution (e : Entry c p s) :
    ∃ final, ClosedExecution c p (trace c p s) s final ∧ Stable p s final ∧
      final.regs.get? .PC = some c.caller ∧ final.regs.get? .x1 = some c.caller ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0#64 ∧
      mappedBytes (p.view final) c.output 8 = c.result p s ∧ Outside p s final [c.wholeFrame, c.out] := by
  have b := e.1
  obtain ⟨t, call⟩ := invocation b e.2
  obtain ⟨u, ran, st, at5, stack, word, frame⟩ := checkedStream b call
  obtain ⟨v, reload, active, mem, node, out, slot, saved⟩ := resume b call st at5 stack word frame
  have q : Saved c p s v := ⟨out, saved, fun a h => by rw [mem]; exact widened b call frame a h⟩
  obtain ⟨k, filtered, choice⟩ := select b active q node slot
  obtain ⟨z, last, stable, pc, link, sp, zero, output, outside⟩ := finish b choice
  refine ⟨z, ?_, stable, pc, link, sp, zero, output, outside⟩
  have tail : Prefix c p (c.live p s) (suffixPath c p s) u z := by
    rw [suffixEq]
    exact reload.append (filtered.append last)
  have rest : ClosedExecution c p ((suffixPath c p s).map (fun i => Event.wrapper i (c.live p s))) u z := by
    simpa only [List.append_nil] using tail.asClosed b (.done z pc)
  simp only [trace, invocationTrace b call]
  exact call.path.asClosed b (liftStream b ran rest)

end Libp2p.AppStream.RISCV64
