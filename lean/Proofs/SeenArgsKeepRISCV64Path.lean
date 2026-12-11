import Proofs.SeenArgsKeepRISCV64Locality
import Requirements.SeenArgsKeepRISCV64Equal

namespace Libp2p.SeenArgsKeep.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 7)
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

private theorem alignedWord {p : Address} (valid : (⟨p, 16⟩ : Region).Valid)
    (aligned : p.toNat % 8 = 0) (half : Fin 2) :
    (p + halfOffset half).toNat % 8 = 0 := by
  change p.toNat + 16 ≤ 2^64 at valid
  have bound := half.isLt
  unfold halfOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * half.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + 8 * half.val < 2^64 by omega)]
  omega

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input) (outputArg : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) s
      (publicTrace base input output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = referenceMemory p s input output := by
  let h := header p s input
  let result := reference h
  let pa := p.physical (output + halfOffset 0)
  let pb := p.physical (output + halfOffset 1)
  have zero : ∀ address : Address, address + BitVec.ofNat 64 0 = address := BitVec.add_zero
  let t1 := writeAdvanced base 0 s .x5 h.indexOffset
  have step0 : ClosedSingle p base input output stop 0 s t1 :=
    closed_load b (Stable.refl p s) rfl imageHere 0 entry inputArg
      8 (by decide) .offset (alignedWord b.inputValid b.inputAligned 1) (by decide +kernel)
      (.Regidx 5) .x5 (by decide) rfl rfl (fun _ _ => rfl)
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  have ptr1 : t1.regs.get? .x10 = some input := by
    simp (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put, read_put_other, inputArg]
  let t2 := writeAdvanced base 1 t1 .x6 h.capacity
  have step1 : ClosedSingle p base input output stop 1 t1 t2 := by
    simpa only [zero, t2, h, header] using (closed_load b stable1 rfl imageHere 1 pc1 ptr1
      0 (by decide) (by rw [zero]; exact .capacity) (alignedWord b.inputValid b.inputAligned 0)
      (by decide +kernel) (.Regidx 6) .x6 (by decide) rfl rfl (fun _ _ => rfl))
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  have mem2 : ImageMapped (p.view t2) base := MemStable.image rfl imageHere
  let t3 := writeAdvanced base 2 t2 .x6 result.slots
  have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
    apply closed_write b stable2 mem2 2 pc2 .x6 result.slots (by decide)
    intro m regs
    change (execute_RTYPE (.Regidx 6) (.Regidx 6) (.Regidx 6) .ADD).run m = _
    have cap : m.regs.get? .x6 = some h.capacity := by
      rw [regs]
      simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    have slots : result.slots = h.capacity + h.capacity := reference_slots h
    rw [slots]
    exact ShellSize.RISCV64.execute_add _ _ _ _ _ _ _ (readX6 m _ cap) (readX6 m _ cap) rfl
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have out3 : t3.regs.get? .x11 = some output := (stable3.1.registers .x11 rfl).trans outputArg
  have offset3 : t3.regs.get? .x5 = some result.indexOffset := by
    simp (disch := decide) only [t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    rfl
  let t4 := stored base pa result.indexOffset 3 t3
  have mem3 : ImageMapped (p.view t3) base := MemStable.image rfl imageHere
  have step3 : ClosedSingle p base input output stop 3 t3 t4 := by
    apply closed_store b stable3 mem3 3 pc3 out3 result.indexOffset 0 0 (.Regidx 5) (by decide +kernel)
      (alignedWord b.outputValid b.outputAligned 0) rfl
    intro m regs
    apply readX5
    rw [regs]
    simpa (disch := decide) only [prepared, read_put_other] using offset3
  have stable4 : Stable p s t4 :=
    (stable_patch b (stable3.put .nextPC _ rfl) 0 result.indexOffset).put .PC _ rfl
  have mem4 : ImageMapped (p.view t4) base :=
    image_patched (t := prepared base 3 t3) b imageHere 0 result.indexOffset
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have out4 : t4.regs.get? .x11 = some output := (stable4.1.registers .x11 rfl).trans outputArg
  have slots4 : t4.regs.get? .x6 = some result.slots := by
    simp (disch := decide) only [t4, t3, stored, patch_regs,
      writeAdvanced, finishAt, prepared, read_put, read_put_other]
  let t5 := stored base pb result.slots 4 t4
  have step4 : ClosedSingle p base input output stop 4 t4 t5 := by
    apply closed_store b stable4 mem4 4 pc4 out4 result.slots 1 8 (.Regidx 6) (by decide +kernel)
      (alignedWord b.outputValid b.outputAligned 1) rfl
    intro m regs
    apply readX6
    rw [regs]
    simpa (disch := decide) only [prepared, read_put_other] using slots4
  have stable5 : Stable p s t5 :=
    (stable_patch b (stable4.put .nextPC _ rfl) 1 result.slots).put .PC _ rfl
  have mem5 : ImageMapped (p.view t5) base :=
    image_patched (t := prepared base 4 t4) b mem4 1 result.slots
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x10 0#64
  have step5 : ClosedSingle p base input output stop 5 t5 t6 :=
    closed_write b stable5 mem5 5 pc5 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 6 t6 stop
  have step6 : ClosedSingle p base input output stop 6 t6 final :=
    closed_return b stable6 mem5 6 pc6 rfl ((stable6.1.registers .x1 rfl).trans link)
  have e0 : observe base (siteAt 0) s = publicEvent base input output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 8#64, 8)) (s.regs.get? .x10)) = _
    rw [inputArg]
    rfl
  have e1 : observe base (siteAt 1) t1 = publicEvent base input output 1 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t1.regs.get? .x10)) = _
    rw [ptr1, Option.map_some, BitVec.add_zero]
    rfl
  have e3 : observe base (siteAt 3) t3 = publicEvent base input output 3 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t3.regs.get? .x11)) = _
    rw [out3, Option.map_some, BitVec.add_zero]
    rfl
  have e4 : observe base (siteAt 4) t4 = publicEvent base input output 4 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 8#64, 8)) (t4.regs.get? .x11)) = _
    rw [out4]
    rfl
  have replay := step0.cons (step1.cons (step2.cons (step3.cons
    (step4.cons (step5.cons (step6.cons (ClosedExecution.done final (read_put _ _ _))))))))
  rw [e0, e1, e3, e4] at replay
  refine ⟨final, replay, stable_branch stable6 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t6, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · change (patchWord (prepared base 4 t4) pb result.slots).mem = _
    apply patchWord_mem_congr
    exact patchWord_mem_congr (prepared base 3 t3) s _ _ rfl

end Libp2p.SeenArgsKeep.RISCV64
