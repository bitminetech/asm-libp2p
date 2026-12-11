import Proofs.RoomRISCV64Locality
import Proofs.ShellSizeRISCV64Steps


namespace Libp2p.Room.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 16)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem arithmetic_event (base input reserve output : Address) (s : Machine)
    (i : Fin 16) (range : 3 ≤ i.val ∧ i.val ≤ 12) :
    observe base (siteAt i) s = publicEvent base input reserve output i := by
  have cases : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 := by
    have : i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨
        i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by omega
    simpa only [Fin.ext_iff] using this
  rcases cases with h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl

private theorem cons_public
    {p : Placement} {base input reserve output stop : Address} {i : Fin 16} {s t u : Machine}
    {trace : List Observation}
    (step : ClosedSingle p base input reserve output stop i s t)
    (event : observe base (siteAt i) s = publicEvent base input reserve output i)
    (rest : ClosedExecution base stop (PeerSafe p base input reserve output stop) t trace u) :
    ClosedExecution base stop (PeerSafe p base input reserve output stop) s
      (publicEvent base input reserve output i :: trace) u :=
  event ▸ step.cons rest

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

private theorem readX10 (s : Machine) (x : Address) (known : s.regs.get? .x10 = some x) :
    (rX_bits (.Regidx 10)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 x known]

private theorem readX11 (s : Machine) (x : Address) (known : s.regs.get? .x11 = some x) :
    (rX_bits (.Regidx 11)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 x known]

private theorem readX29 (s : Machine) (x : Address) (known : s.regs.get? .x29 = some x) :
    (rX_bits (.Regidx 29)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 x known]

private theorem site3_handler (m : Machine) (x : Address)
    (read5 : m.regs.get? .x5 = some x) :
    (executeScalar (siteAt 3).scalar).run m =
      .ok (.Retire_Success ()) (put m .x28 (borrow x 24)) := by
  apply execute_sltiu (value := x)
  · exact readX5 m x read5
  · rfl

private theorem site4_handler (m : Machine) (x : Address)
    (read5 : m.regs.get? .x5 = some x) :
    (executeScalar (siteAt 4).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (x + (-24))) := by
  apply Libp2p.ShellSize.RISCV64.execute_addi (value := x)
  · exact readX5 m x read5
  · rfl

private theorem site5_handler (m : Machine) (x y : Address)
    (read5 : m.regs.get? .x5 = some x) (read6 : m.regs.get? .x6 = some y) :
    (executeScalar (siteAt 5).scalar).run m =
      .ok (.Retire_Success ()) (put m .x29 (borrow x y)) := by
  apply execute_sltu (x := x) (y := y)
  · exact readX5 m x read5
  · exact readX6 m y read6
  · rfl

private theorem site6_handler (m : Machine) (x y : Address)
    (read5 : m.regs.get? .x5 = some x) (read6 : m.regs.get? .x6 = some y) :
    (executeScalar (siteAt 6).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (x - y)) := by
  apply execute_sub (x := x) (y := y)
  · exact readX5 m x read5
  · exact readX6 m y read6
  · rfl

private theorem site7_handler (m : Machine) (x y : Address)
    (read28 : m.regs.get? .x28 = some x) (read29 : m.regs.get? .x29 = some y) :
    (executeScalar (siteAt 7).scalar).run m =
      .ok (.Retire_Success ()) (put m .x28 (x ||| y)) := by
  apply execute_or (x := x) (y := y)
  · exact readX28 m x read28
  · exact readX29 m y read29
  · rfl

private theorem site8_handler (m : Machine) (x y : Address)
    (read5 : m.regs.get? .x5 = some x) (read7 : m.regs.get? .x7 = some y) :
    (executeScalar (siteAt 8).scalar).run m =
      .ok (.Retire_Success ()) (put m .x29 (borrow x y)) := by
  apply execute_sltu (x := x) (y := y)
  · exact readX5 m x read5
  · exact readX7 m y read7
  · rfl

private theorem site9_handler (m : Machine) (x y : Address)
    (read5 : m.regs.get? .x5 = some x) (read7 : m.regs.get? .x7 = some y) :
    (executeScalar (siteAt 9).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (x - y)) := by
  apply execute_sub (x := x) (y := y)
  · exact readX5 m x read5
  · exact readX7 m y read7
  · rfl

private theorem site10_handler (m : Machine) (x y : Address)
    (read28 : m.regs.get? .x28 = some x) (read29 : m.regs.get? .x29 = some y) :
    (executeScalar (siteAt 10).scalar).run m =
      .ok (.Retire_Success ()) (put m .x28 (x ||| y)) := by
  apply execute_or (x := x) (y := y)
  · exact readX28 m x read28
  · exact readX29 m y read29
  · rfl

private theorem site11_handler (m : Machine) (x : Address)
    (read28 : m.regs.get? .x28 = some x) :
    (executeScalar (siteAt 11).scalar).run m =
      .ok (.Retire_Success ()) (put m .x28 (x + (-1))) := by
  apply Libp2p.ShellSize.RISCV64.execute_addi (value := x)
  · exact readX28 m x read28
  · rfl

private theorem site12_handler (m : Machine) (x y : Address)
    (read5 : m.regs.get? .x5 = some x) (read28 : m.regs.get? .x28 = some y) :
    (executeScalar (siteAt 12).scalar).run m =
      .ok (.Retire_Success ()) (put m .x5 (x &&& y)) := by
  apply execute_and (x := x) (y := y)
  · exact readX5 m x read5
  · exact readX28 m y read28
  · rfl

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem commit_output {p : Placement} {s t13 : Machine} {base input reserve output stop value : Address}
    (b : Boundary p s base input reserve output stop)
    (imageHere : ImageMapped (p.view t13) base)
    (stable13 : Stable p s t13) (mem13 : t13.mem = s.mem)
    (pc13 : t13.regs.get? .PC = some (sitePC base 13))
    (out13 : t13.regs.get? .x12 = some output) (link : s.regs.get? .x1 = some stop)
    (value13 : t13.regs.get? .x5 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input reserve output stop) t13
      (([13, 14, 15] : List (Fin 16)).map (publicEvent base input reserve output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t14 := stored base (p.physical output) value t13
  have step13 : ClosedSingle p base input reserve output stop 13 t13 t14 :=
    closed_store b stable13 imageHere pc13 out13 value value13
  have stable14 : Stable p s t14 := (stable_patch b (stable13.put .nextPC _ rfl) value).put .PC _ rfl
  have image14 : ImageMapped (p.view t14) base := image_patched (t := prepared base 13 t13) b imageHere value
  have pc14 : t14.regs.get? .PC = some (sitePC base 14) := by
    rw [← next_pc base 13 14 (by decide)]
    exact read_put _ _ _
  let t15 := writeAdvanced base 14 t14 .x10 0#64
  have step14 : ClosedSingle p base input reserve output stop 14 t14 t15 :=
    closed_write b stable14 image14 14 pc14 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable15 : Stable p s t15 := stable_write stable14 _ _ _ _ rfl
  have pc15 : t15.regs.get? .PC = some (sitePC base 15) := by
    rw [← next_pc base 14 15 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 15 t15 stop
  have step15 : ClosedSingle p base input reserve output stop 15 t15 final :=
    closed_return b stable15 image14 15 pc15 rfl ((stable15.1.registers .x1 rfl).trans link)
  have e13 : observe base (siteAt 13) t13 = publicEvent base input reserve output 13 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t13.regs.get? .x12)) = _
    rw [out13, Option.map_some, BitVec.add_zero]
    rfl
  have replay := step13.cons (step14.cons (step15.cons (ClosedExecution.done final (read_put _ _ _))))
  rw [e13] at replay
  refine ⟨final, replay, stable_branch stable15 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t15, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 13 t13) s _ _ mem13

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
private theorem arithmetic_suffix {p : Placement} {s t8 : Machine}
    {base input reserve output stop : Address}
    (b : Boundary p s base input reserve output stop)
    (imageHere : ImageMapped (p.view t8) base)
    (stable8 : Stable p s t8) (mem8 : t8.mem = s.mem)
    (pc8 : t8.regs.get? .PC = some (sitePC base 8))
    (outputArg : s.regs.get? .x12 = some output)
    (link : s.regs.get? .x1 = some stop)
    (count8 : t8.regs.get? .x5 = some
      ((sizing p s input reserve).size + (-24) - (sizing p s input reserve).count))
    (reserve8 : t8.regs.get? .x7 = some (sizing p s input reserve).reserve)
    (borrow8 : t8.regs.get? .x28 = some
      (borrow (sizing p s input reserve).size 24 |||
        borrow ((sizing p s input reserve).size + (-24)) (sizing p s input reserve).count)) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input reserve output stop) t8
      (([8, 9, 10, 11, 12, 13, 14, 15] : List (Fin 16)).map
        (publicEvent base input reserve output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (reference (sizing p s input reserve))).mem := by
  let h := sizing p s input reserve
  let afterHeader := h.size + (-24)
  let afterCount := afterHeader - h.count
  let first := borrow h.size 24
  let second := borrow afterHeader h.count
  let third := borrow afterCount h.reserve
  let combined := first ||| second
  let mask := (combined ||| third) + (-1)
  let value := reference h
  have mask_value : (afterCount - h.reserve) &&& mask = value := by
    simpa only [afterCount, afterHeader, combined, first, second, third, mask, value, BitVec.sub_eq_add_neg] using masked_room h
  let t9 := writeAdvanced base 8 t8 .x29 (third)
  have step8 : ClosedSingle p base input reserve output stop 8 t8 t9 := by
    apply closed_write b stable8 imageHere 8 pc8 .x29 (third) (by decide)
    intro m regs
    apply site8_handler m (afterCount) (h.reserve)
    ·
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using count8
    ·
      rw [regs]
      simpa (disch := decide) only [prepared, read_put_other] using reserve8
  have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced base 9 t9 .x5 (afterCount - h.reserve)
  have step9 : ClosedSingle p base input reserve output stop 9 t9 t10 := by
    apply closed_write b stable9 imageHere 9 pc9 .x5 (afterCount - h.reserve) (by decide)
    intro m regs
    apply site9_handler m (afterCount) (h.reserve)
    ·
      rw [regs]
      simp (disch := decide) only [t9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
      exact count8
    ·
      rw [regs]
      simp (disch := decide) only [t9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
      exact reserve8
  have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced base 10 t10 .x28 (combined ||| third)
  have step10 : ClosedSingle p base input reserve output stop 10 t10 t11 := by
    apply closed_write b stable10 imageHere 10 pc10 .x28 (combined ||| third) (by decide)
    intro m regs
    apply site10_handler m (combined) (third)
    ·
      rw [regs]
      simp (disch := decide) only [t10, t9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
      exact borrow8
    ·
      rw [regs]
      simp (disch := decide) only [t10, t9, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable11 : Stable p s t11 := stable_write stable10 _ _ _ _ rfl
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 11 t11 .x28 (mask)
  have step11 : ClosedSingle p base input reserve output stop 11 t11 t12 := by
    apply closed_write b stable11 imageHere 11 pc11 .x28 (mask) (by decide)
    intro m regs
    apply site11_handler m (combined ||| third)
    ·
      rw [regs]
      simp (disch := decide) only [t11, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced base 12 t12 .x5 (value)
  have step12 : ClosedSingle p base input reserve output stop 12 t12 t13 := by
    apply closed_write b stable12 imageHere 12 pc12 .x5 (value) (by decide)
    intro m regs
    rw [← mask_value]
    apply site12_handler m (afterCount - h.reserve) (mask)
    ·
      rw [regs]
      simp (disch := decide) only [t12, t11, t10, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    ·
      rw [regs]
      simp (disch := decide) only [t12, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable13 : Stable p s t13 := stable_write stable12 _ _ _ _ rfl
  have pc13 : t13.regs.get? .PC = some (sitePC base 13) := by
    rw [← next_pc base 12 13 (by decide)]
    exact read_put _ _ _
  have out13 : t13.regs.get? .x12 = some output := (stable13.1.registers .x12 rfl).trans outputArg
  have result13 : t13.regs.get? .x5 = some value := by
    simp (disch := decide) only [t13, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, suffix, stable, status, mem⟩ :=
    commit_output (t13 := t13) b imageHere stable13 mem8 pc13 out13 link result13
  exact ⟨final, cons_public step8 (arithmetic_event base input reserve output _ 8 (by decide)) (cons_public step9 (arithmetic_event base input reserve output _ 9 (by decide)) (cons_public step10 (arithmetic_event base input reserve output _ 10 (by decide)) (cons_public step11 (arithmetic_event base input reserve output _ 11 (by decide)) (cons_public step12 (arithmetic_event base input reserve output _ 12 (by decide)) (suffix))))), stable, status, mem⟩

set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input reserve output stop : Address}
    (b : Boundary p s base input reserve output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input)
    (reserveArg : s.regs.get? .x11 = some reserve)
    (outputArg : s.regs.get? .x12 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input reserve output stop) s
      (publicTrace base input reserve output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (reference (sizing p s input reserve))).mem := by
  let h := sizing p s input reserve
  let afterHeader := h.size + (-24)
  let afterCount := afterHeader - h.count
  let first := borrow h.size 24
  let second := borrow afterHeader h.count
  let combined := first ||| second
  have alignCount : (input + 16).toNat % 8 = 0 := by
    have valid := b.inputValid
    change input.toNat + 24 ≤ 2 ^ 64 at valid
    have aligned := b.inputAligned
    rw [BitVec.toNat_add]
    change (input.toNat + 16) % (2 ^ 64) % 8 = 0
    rw [Nat.mod_eq_of_lt (show input.toNat + 16 < 2 ^ 64 by omega)]
    omega
  let t1 := writeAdvanced base 0 s .x5 h.size
  have step0 : ClosedSingle p base input reserve output stop 0 s t1 := by
    exact closed_load b (Stable.refl p s) rfl imageHere 0 entry 0 (.Regidx 10) (.Regidx 5) .x5
      (by decide) rfl input input (BitVec.add_zero _) .size b.inputAligned
      (fun m regs => readX10 m input (by simpa (disch := decide) only [regs, prepared, read_put_other] using inputArg))
      rfl (fun _ _ => rfl)
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x6 h.count
  have step1 : ClosedSingle p base input reserve output stop 1 t1 t2 := by
    exact closed_load b stable1 rfl imageHere 1 pc1 16 (.Regidx 10) (.Regidx 6) .x6
      (by decide) rfl input (input + 16) rfl .count alignCount
      (fun m regs => readX10 m input (by
        simpa (disch := decide) only [regs, t1, writeAdvanced, prepared, finishAt, read_put_other] using inputArg))
      rfl (fun _ _ => rfl)
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x7 h.reserve
  have step2 : ClosedSingle p base input reserve output stop 2 t2 t3 := by
    exact closed_load b stable2 rfl imageHere 2 pc2 0 (.Regidx 11) (.Regidx 7) .x7
      (by decide) rfl reserve reserve (BitVec.add_zero _) .reserveWord b.reserveAligned
      (fun m regs => readX11 m reserve (by
        simpa (disch := decide) only [regs, t2, t1, writeAdvanced, prepared, finishAt, read_put_other] using reserveArg))
      rfl (fun _ _ => rfl)
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced base 3 t3 .x28 (first)
  have step3 : ClosedSingle p base input reserve output stop 3 t3 t4 := by
    apply closed_write b stable3 imageHere 3 pc3 .x28 (first) (by decide)
    intro m regs
    apply site3_handler m (h.size)
    ·
      rw [regs]
      simp (disch := decide) only [t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced base 4 t4 .x5 (afterHeader)
  have step4 : ClosedSingle p base input reserve output stop 4 t4 t5 := by
    apply closed_write b stable4 imageHere 4 pc4 .x5 (afterHeader) (by decide)
    intro m regs
    apply site4_handler m (h.size)
    ·
      rw [regs]
      simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x29 (second)
  have step5 : ClosedSingle p base input reserve output stop 5 t5 t6 := by
    apply closed_write b stable5 imageHere 5 pc5 .x29 (second) (by decide)
    intro m regs
    apply site5_handler m (afterHeader) (h.count)
    ·
      rw [regs]
      simp (disch := decide) only [t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    ·
      rw [regs]
      simp (disch := decide) only [t5, t4, t3, t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x5 (afterCount)
  have step6 : ClosedSingle p base input reserve output stop 6 t6 t7 := by
    apply closed_write b stable6 imageHere 6 pc6 .x5 (afterCount) (by decide)
    intro m regs
    apply site6_handler m (afterHeader) (h.count)
    ·
      rw [regs]
      simp (disch := decide) only [t6, t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    ·
      rw [regs]
      simp (disch := decide) only [t6, t5, t4, t3, t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced base 7 t7 .x28 (combined)
  have step7 : ClosedSingle p base input reserve output stop 7 t7 t8 := by
    apply closed_write b stable7 imageHere 7 pc7 .x28 (combined) (by decide)
    intro m regs
    apply site7_handler m (first) (second)
    ·
      rw [regs]
      simp (disch := decide) only [t7, t6, t5, t4, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    ·
      rw [regs]
      simp (disch := decide) only [t7, t6, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  have count8 : t8.regs.get? .x5 = some afterCount := by
    simp (disch := decide) only [t8, t7, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have reserve8 : t8.regs.get? .x7 = some h.reserve := by
    simp (disch := decide) only [t8, t7, t6, t5, t4, t3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have borrow8 : t8.regs.get? .x28 = some combined := by
    simp (disch := decide) only [t8, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, suffix, stable, status, mem⟩ :=
    arithmetic_suffix (t8 := t8) b imageHere stable8 rfl pc8 outputArg link count8 reserve8 borrow8
  have e0 : observe base (siteAt 0) s = publicEvent base input reserve output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (s.regs.get? .x10)) = _
    rw [inputArg, Option.map_some, BitVec.add_zero]
    rfl
  have e1 : observe base (siteAt 1) t1 = publicEvent base input reserve output 1 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 16#64, 8)) (t1.regs.get? .x10)) = _
    have ptr : t1.regs.get? .x10 = some input := by
      simpa (disch := decide) only [t1, writeAdvanced, prepared, finishAt, read_put_other] using inputArg
    rw [ptr, Option.map_some]
    rfl
  have e2 : observe base (siteAt 2) t2 = publicEvent base input reserve output 2 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t2.regs.get? .x11)) = _
    have ptr : t2.regs.get? .x11 = some reserve := (stable2.1.registers .x11 rfl).trans reserveArg
    rw [ptr, Option.map_some, BitVec.add_zero]
    rfl
  exact ⟨final, cons_public step0 e0 (cons_public step1 e1 (cons_public step2 e2 (cons_public step3 (arithmetic_event base input reserve output _ 3 (by decide)) (cons_public step4 (arithmetic_event base input reserve output _ 4 (by decide)) (cons_public step5 (arithmetic_event base input reserve output _ 5 (by decide)) (cons_public step6 (arithmetic_event base input reserve output _ 6 (by decide)) (cons_public step7 (arithmetic_event base input reserve output _ 7 (by decide)) (suffix)))))))), stable, status, mem⟩

end Libp2p.Room.RISCV64
