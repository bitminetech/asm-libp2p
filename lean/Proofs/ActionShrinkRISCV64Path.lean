import Proofs.ActionShrinkRISCV64Locality
import Requirements.ActionShrinkRISCV64Equal
import Proofs.ShellRoomRISCV64Steps

namespace Libp2p.ActionShrink.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 9)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX5 (s : Machine) (x : Address) (known : s.regs.get? .x5 = some x) :
    (rX_bits (.Regidx 5)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 x known]

private theorem readX6 (s : Machine) (x : Address) (known : s.regs.get? .x6 = some x) :
    (rX_bits (.Regidx 6)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 x known]

private theorem patch_regs (s : Machine) (p word : Address) :
    (patchWord s p word).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons head tail ih => exact ih _

private theorem readX7 (s : Machine) (x : Address) (known : s.regs.get? .x7 = some x) :
    (rX_bits (.Regidx 7#5)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x known]

private theorem readX10 (s : Machine) (x : Address) (known : s.regs.get? .x10 = some x) :
    (rX_bits (.Regidx 10#5)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 x known]

private theorem readX11 (s : Machine) (x : Address) (known : s.regs.get? .x11 = some x) :
    (rX_bits (.Regidx 11#5)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 x known]

private theorem readX12 (s : Machine) (x : Address) (known : s.regs.get? .x12 = some x) :
    (rX_bits (.Regidx 12#5)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x known]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input action count stop : Address}
    (b : Boundary p s base input action count stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input) (actionArg : s.regs.get? .x11 = some action)
    (countArg : s.regs.get? .x12 = some count)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input action count stop) s
      (publicTrace base input action count) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory p s input action count := by
  let h := fields p s input action count
  let result := reference h
  let pa := p.physical action
  let pb := p.physical count
  have stable0 := Stable.refl p s
  have pc0 := entry
  let t0 := s
  have ptr0 : t0.regs.get? .x10 = some input :=
    inputArg
  let t1 := writeAdvanced base 0 t0 .x5 h.requested
  have step0 : ClosedSingle p base input action count stop 0 t0 t1 := by
    apply closed_load b stable0 rfl imageHere 0 pc0 .request b.inputAligned
      (.Regidx 10) (.Regidx 5) .x5 (by decide) rfl rfl
    intro m regs
    apply readX10
    rw [regs]
    simpa (disch := decide) only [prepared, read_put_other] using ptr0
    intro m v
    rfl
  have stable1 : Stable p s t1 := stable_write stable0 _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  have ptr1 : t1.regs.get? .x11 = some action :=
    (stable1.1.registers .x11 rfl).trans actionArg
  let t2 := writeAdvanced base 1 t1 .x6 h.size
  have step1 : ClosedSingle p base input action count stop 1 t1 t2 := by
    apply closed_load b stable1 rfl imageHere 1 pc1 .size b.actionAligned
      (.Regidx 11) (.Regidx 6) .x6 (by decide) rfl rfl
    intro m regs
    apply readX11
    rw [regs]
    simpa (disch := decide) only [prepared, read_put_other] using ptr1
    intro m v
    rfl
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  have ptr2 : t2.regs.get? .x12 = some count :=
    (stable2.1.registers .x12 rfl).trans countArg
  let t3 := writeAdvanced base 2 t2 .x7 h.count
  have step2 : ClosedSingle p base input action count stop 2 t2 t3 := by
    apply closed_load b stable2 rfl imageHere 2 pc2 .count b.countAligned
      (.Regidx 12) (.Regidx 7) .x7 (by decide) rfl rfl
    intro m regs
    apply readX12
    rw [regs]
    simpa (disch := decide) only [prepared, read_put_other] using ptr2
    intro m v
    rfl
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have mem3 : ImageMapped (p.view t3) base := MemStable.image rfl imageHere
  let t4 := writeAdvanced base 3 t3 .x6 (h.size - h.requested)
  have step3 : ClosedSingle p base input action count stop 3 t3 t4 := by
    apply closed_write b stable3 mem3 3 pc3 .x6 (h.size - h.requested) (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 5) (.Regidx 6) (.Regidx 6) .SUB).run m = _
    have left : m.regs.get? .x6 = some h.size := by
      rw [regs]
      simp (disch := decide) only [t3, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    have right : m.regs.get? .x5 = some h.requested := by
      rw [regs]
      simp (disch := decide) only [t3, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    exact ShellRoom.RISCV64.execute_sub _ _ _ _ _ _ _ (readX6 m _ left) (readX5 m _ right) rfl
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have mem4 : ImageMapped (p.view t4) base := MemStable.image rfl imageHere
  let t5 := writeAdvanced base 4 t4 .x7 result.count
  have step4 : ClosedSingle p base input action count stop 4 t4 t5 := by
    apply closed_write b stable4 mem4 4 pc4 .x7 result.count (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 6) (.Regidx 7) (.Regidx 7) .SUB).run m = _
    have left : m.regs.get? .x7 = some h.count := by
      rw [regs]
      simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    have right : m.regs.get? .x6 = some (h.size - h.requested) := by
      rw [regs]
      simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    rw [← reference_count h]
    exact ShellRoom.RISCV64.execute_sub _ _ _ _ _ _ _ (readX7 m _ left) (readX6 m _ right) rfl
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  have mem5 : ImageMapped (p.view t5) base := MemStable.image rfl imageHere
  have ptr5 : t5.regs.get? .x11 = some action := (stable5.1.registers .x11 rfl).trans actionArg
  have source5 : t5.regs.get? .x5 = some result.size := by
    simp (disch := decide) only [t5, t5, t4, t3, t2, t1, stored, patch_regs,
      writeAdvanced, finishAt, prepared, read_put, read_put_other]
    rfl
  let t6 := stored base pa result.size 5 t5
  have step5 : ClosedSingle p base input action count stop 5 t5 t6 := by
    apply closed_store b stable5 mem5 5 pc5 result.size 0 (.Regidx 11) (.Regidx 5)
      b.actionAligned rfl
    · intro m regs
      apply readX11
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using ptr5
    · intro m regs
      apply readX5
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using source5
  have stable6 : Stable p s t6 :=
    (stable_patch b (stable5.put .nextPC _ rfl) 0 result.size).put .PC _ rfl
  have mem6 : ImageMapped (p.view t6) base :=
    image_patched (t := prepared base 5 t5) b imageHere 0 result.size
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  have ptr6 : t6.regs.get? .x12 = some count := (stable6.1.registers .x12 rfl).trans countArg
  have source6 : t6.regs.get? .x7 = some result.count := by
    simp (disch := decide) only [t6, t5, t4, t3, t2, t1, stored, patch_regs,
      writeAdvanced, finishAt, prepared, read_put, read_put_other]
  let t7 := stored base pb result.count 6 t6
  have step6 : ClosedSingle p base input action count stop 6 t6 t7 := by
    apply closed_store b stable6 mem6 6 pc6 result.count 1 (.Regidx 12) (.Regidx 7)
      b.countAligned rfl
    · intro m regs
      apply readX12
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using ptr6
    · intro m regs
      apply readX7
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using source6
  have stable7 : Stable p s t7 :=
    (stable_patch b (stable6.put .nextPC _ rfl) 1 result.count).put .PC _ rfl
  have mem7 : ImageMapped (p.view t7) base :=
    image_patched (t := prepared base 6 t6) b mem6 1 result.count
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced base 7 t7 .x10 0#64
  have step7 : ClosedSingle p base input action count stop 7 t7 t8 :=
    closed_write b stable7 mem7 7 pc7 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 8 t8 stop
  have step8 : ClosedSingle p base input action count stop 8 t8 final :=
    closed_return b stable8 mem7 8 pc8 rfl ((stable8.1.registers .x1 rfl).trans link)
  have e0 : observe base (siteAt 0) t0 = publicEvent base input action count 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t0.regs.get? .x10)) = _
    rw [ptr0, Option.map_some, BitVec.add_zero]
    rfl
  have e1 : observe base (siteAt 1) t1 = publicEvent base input action count 1 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t1.regs.get? .x11)) = _
    rw [ptr1, Option.map_some, BitVec.add_zero]
    rfl
  have e2 : observe base (siteAt 2) t2 = publicEvent base input action count 2 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t2.regs.get? .x12)) = _
    rw [ptr2, Option.map_some, BitVec.add_zero]
    rfl
  have e5 : observe base (siteAt 5) t5 = publicEvent base input action count 5 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t5.regs.get? .x11)) = _
    rw [ptr5, Option.map_some, BitVec.add_zero]
    rfl
  have e6 : observe base (siteAt 6) t6 = publicEvent base input action count 6 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t6.regs.get? .x12)) = _
    rw [ptr6, Option.map_some, BitVec.add_zero]
    rfl
  have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons
    (step5.cons (step6.cons (step7.cons (step8.cons (ClosedExecution.done final
      (read_put _ _ _))))))))))
  rw [e0, e1, e2, e5, e6] at replay
  refine ⟨final, replay, stable_branch stable8 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t8, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · change (patchWord (prepared base 6 t6) pb result.count).mem = _
    apply patchWord_mem_congr
    exact patchWord_mem_congr (prepared base 5 t5) s _ _ rfl

end Libp2p.ActionShrink.RISCV64
