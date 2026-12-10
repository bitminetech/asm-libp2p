import Proofs.ShellRoomRISCV64Locality
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellRoom.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 13)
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

private theorem readX7 (s : Machine) (x : Address) (known : s.regs.get? .x7 = some x) :
    (rX_bits (.Regidx 7)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 x known]

private theorem readX28 (s : Machine) (x : Address) (known : s.regs.get? .x28 = some x) :
    (rX_bits (.Regidx 28)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 x known]

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem commit_output {p : Placement} {s t10 : Machine} {base input output stop value : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view t10) base)
    (stable10 : Stable p s t10) (mem10 : t10.mem = s.mem)
    (pc10 : t10.regs.get? .PC = some (sitePC base 10))
    (out10 : t10.regs.get? .x11 = some output) (link : s.regs.get? .x1 = some stop)
    (value10 : t10.regs.get? .x5 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) t10
      (([10, 11, 12] : List (Fin 13)).map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t11 := stored base (p.physical output) value t10
  have step10 : ClosedSingle p base input output stop 10 t10 t11 :=
    closed_store b stable10 imageHere pc10 out10 value value10
  have stable11 : Stable p s t11 := (stable_patch b (stable10.put .nextPC _ rfl) value).put .PC _ rfl
  have image11 : ImageMapped (p.view t11) base := image_patched (t := prepared base 10 t10) b imageHere value
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 11 t11 .x10 0#64
  have step11 : ClosedSingle p base input output stop 11 t11 t12 :=
    closed_write b stable11 image11 11 pc11 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 12 t12 stop
  have step12 : ClosedSingle p base input output stop 12 t12 final :=
    closed_return b stable12 image11 12 pc12 rfl ((stable12.1.registers .x1 rfl).trans link)
  have e10 : observe base (siteAt 10) t10 = publicEvent base input output 10 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t10.regs.get? .x11)) = _
    rw [out10, Option.map_some, BitVec.add_zero]
    rfl
  have replay := step10.cons (step11.cons (step12.cons (ClosedExecution.done final (read_put _ _ _))))
  rw [e10] at replay
  refine ⟨final, replay, stable_branch stable12 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t12, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 10 t10) s _ _ mem10

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem finish {p : Placement} {s t7 : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view t7) base)
    (stable7 : Stable p s t7) (mem7 : t7.mem = s.mem)
    (pc7 : t7.regs.get? .PC = some (sitePC base 7))
    (outputArg : s.regs.get? .x11 = some output) (link : s.regs.get? .x1 = some stop)
    (remain7 : t7.regs.get? .x5 = some ((header p s input).size - (header p s input).offset))
    (count7 : t7.regs.get? .x7 = some (header p s input).count)
    (combined7 : t7.regs.get? .x28 = some
      (borrow (header p s input).size (header p s input).offset |||
        borrow ((header p s input).size - (header p s input).offset) (header p s input).count)) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) t7
      (([7, 8, 9, 10, 11, 12] : List (Fin 13)).map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (reference (header p s input))).mem := by
  let h := header p s input
  let remain := h.size - h.offset
  let combined := borrow h.size h.offset ||| borrow remain h.count
  let mask := combined + (-1 : BitVec 64)
  let value := reference h
  have mask_value : (remain - h.count) &&& mask = value := masked_room h
  let t8 := writeAdvanced base 7 t7 .x28 (mask)
  have step7 : ClosedSingle p base input output stop 7 t7 t8 := by
    apply closed_write b stable7 imageHere 7 pc7 .x28 (mask) (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_addi (value := combined)
    · apply readX28
      rw [regs]
      simpa (disch := decide) only [writeAdvanced, finishAt, prepared, read_put, read_put_other] using combined7
    · rfl
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced base 8 t8 .x5 (remain - h.count)
  have step8 : ClosedSingle p base input output stop 8 t8 t9 := by
    apply closed_write b stable8 imageHere 8 pc8 .x5 (remain - h.count) (by decide)
    intro m regs
    apply execute_sub (x := remain) (y := h.count)
    · apply readX5
      rw [regs]
      simpa (disch := decide) only [t8, writeAdvanced, finishAt, prepared, read_put, read_put_other] using remain7
    · apply readX7
      rw [regs]
      simpa (disch := decide) only [t8, writeAdvanced, finishAt, prepared, read_put, read_put_other] using count7
    · rfl
  have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced base 9 t9 .x5 (value)
  have step9 : ClosedSingle p base input output stop 9 t9 t10 := by
    apply closed_write b stable9 imageHere 9 pc9 .x5 (value) (by decide)
    intro m regs
    rw [← mask_value]
    apply execute_and (x := remain - h.count) (y := mask)
    · apply readX5
      rw [regs]
      simp (disch := decide) only [t9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX28
      rw [regs]
      simp (disch := decide) only [t9, t8, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  have out10 : t10.regs.get? .x11 = some output := (stable10.1.registers .x11 rfl).trans outputArg
  have value10 : t10.regs.get? .x5 = some value := by
    simp (disch := decide) only [t10, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, last, stable, status, mem⟩ :=
    commit_output (t10 := t10) b imageHere stable10 mem7 pc10 out10 link value10
  exact ⟨final, step7.cons (step8.cons (step9.cons last)), stable, status, mem⟩

set_option maxHeartbeats 5000000 in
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
      final.mem = (patchWord s (p.physical output) (reference (header p s input))).mem := by
  let h := header p s input
  let remain := h.size - h.offset
  let combined := borrow h.size h.offset ||| borrow remain h.count
  have zero : input + BitVec.ofNat 64 0 = input := BitVec.add_zero _
  have align {offset : Nat} (fits : offset + 8 ≤ 24) (multiple : offset % 8 = 0) :
      (input + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    have valid := b.inputValid
    change input.toNat + 24 ≤ 2^64 at valid
    have a := b.inputAligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
      Nat.mod_eq_of_lt (show input.toNat + offset < 2^64 by omega)]
    omega
  let t1 := writeAdvanced base 0 s .x5 (h.size)
  have step0 : ClosedSingle p base input output stop 0 s t1 := by
    simpa only [zero, t1, h, header] using (closed_load b (Stable.refl p s) rfl imageHere 0 entry inputArg
      0 (by decide) (by rw [zero]; exact .size) (align (by decide) (by decide)) (by decide +kernel)
      (.Regidx 5) .x5 (by decide) rfl rfl (fun _ _ => rfl))
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x6 (h.offset)
  have input1 : t1.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put, read_put_other] using inputArg
  have step1 : ClosedSingle p base input output stop 1 t1 t2 := by
    exact (closed_load b stable1 rfl imageHere 1 pc1 input1
      8 (by decide) .offset (align (by decide) (by decide)) (by decide +kernel)
      (.Regidx 6) .x6 (by decide) rfl rfl (fun _ _ => rfl))
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x7 (h.count)
  have input2 : t2.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other] using inputArg
  have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
    exact (closed_load b stable2 rfl imageHere 2 pc2 input2
      16 (by decide) .count (align (by decide) (by decide)) (by decide +kernel)
      (.Regidx 7) .x7 (by decide) rfl rfl (fun _ _ => rfl))
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced base 3 t3 .x28 (borrow h.size h.offset)
  have step3 : ClosedSingle p base input output stop 3 t3 t4 := by
    apply closed_write b stable3 imageHere 3 pc3 .x28 (borrow h.size h.offset) (by decide)
    intro m regs
    apply execute_sltu (x := h.size) (y := h.offset)
    · apply readX5
      rw [regs]
      simp (disch := decide) only [t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX6
      rw [regs]
      simp (disch := decide) only [t3, t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced base 4 t4 .x5 (remain)
  have step4 : ClosedSingle p base input output stop 4 t4 t5 := by
    apply closed_write b stable4 imageHere 4 pc4 .x5 (remain) (by decide)
    intro m regs
    apply execute_sub (x := h.size) (y := h.offset)
    · apply readX5
      rw [regs]
      simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX6
      rw [regs]
      simp (disch := decide) only [t4, t3, t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x6 (borrow remain h.count)
  have step5 : ClosedSingle p base input output stop 5 t5 t6 := by
    apply closed_write b stable5 imageHere 5 pc5 .x6 (borrow remain h.count) (by decide)
    intro m regs
    apply execute_sltu (x := remain) (y := h.count)
    · apply readX5
      rw [regs]
      simp (disch := decide) only [t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX7
      rw [regs]
      simp (disch := decide) only [t5, t4, t3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x28 (combined)
  have step6 : ClosedSingle p base input output stop 6 t6 t7 := by
    apply closed_write b stable6 imageHere 6 pc6 .x28 (combined) (by decide)
    intro m regs
    apply execute_or (x := borrow h.size h.offset) (y := borrow remain h.count)
    · apply readX28
      rw [regs]
      simp (disch := decide) only [t6, t5, t4, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · apply readX6
      rw [regs]
      simp (disch := decide) only [t6, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  have image7 : ImageMapped (p.view t7) base := imageHere
  have remain7 : t7.regs.get? .x5 = some remain := by
    simp (disch := decide) only [t7, t6, t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have count7 : t7.regs.get? .x7 = some h.count := by
    simp (disch := decide) only [t7, t6, t5, t4, t3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have combined7 : t7.regs.get? .x28 = some combined := by
    simp (disch := decide) only [t7, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, last, stable, status, mem⟩ :=
    finish b image7 stable7 rfl pc7 outputArg link remain7 count7 combined7
  have replay := step0.cons (step1.cons (step2.cons (step3.cons
    (step4.cons (step5.cons (step6.cons last))))))
  have e0 : observe base (siteAt 0) s = publicEvent base input output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (s.regs.get? .x10)) = _
    rw [inputArg, Option.map_some, BitVec.add_zero]
    rfl
  have e1 : observe base (siteAt 1) t1 = publicEvent base input output 1 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 8#64, 8)) (t1.regs.get? .x10)) = _
    rw [input1, Option.map_some]
    rfl
  have e2 : observe base (siteAt 2) t2 = publicEvent base input output 2 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 16#64, 8)) (t2.regs.get? .x10)) = _
    rw [input2, Option.map_some]
    rfl
  rw [e0, e1, e2] at replay
  exact ⟨final, replay, stable, status, mem⟩

end Libp2p.ShellRoom.RISCV64
