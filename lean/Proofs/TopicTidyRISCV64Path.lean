import Proofs.TopicTidyRISCV64Locality
import Proofs.ShellSizeRISCV64Steps
import Proofs.ShellRoomRISCV64Steps

namespace Libp2p.TopicTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 11)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX12 (s : Machine) (x : Address) (known : s.regs.get? .x12 = some x) :
    (rX_bits (.Regidx 12)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x known]

private theorem readX11 (s : Machine) (x : Address) (known : s.regs.get? .x11 = some x) :
    (rX_bits (.Regidx 11)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 x known]

private theorem address_aligned (input : Address) (h : input.toNat % 8 = 0)
    (offset width : Nat) (widthCase : width = 4 ∨ width = 8)
    (k : offset % width = 0) : (input + BitVec.ofNat 64 offset).toNat % width = 0 := by
  rcases widthCase with rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega


private theorem write_image {p : Placement} {base : Address} {t : Machine}
    (loaded : ImageMapped (p.view t) base) :
    ImageMapped (p.view (writeAdvanced base 9 t .x10 0#64)) base :=
  MemStable.image rfl loaded

private theorem tail_status (base stop : Address) (t : Machine) :
    (jumpAdvanced base 10 (writeAdvanced base 9 t .x10 0#64) stop).regs.get? .x10 = some 0#64 := by
  simp (disch := decide) only [jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]

private theorem tail_memory (base stop : Address) (t : Machine) :
    (jumpAdvanced base 10 (writeAdvanced base 9 t .x10 0#64) stop).mem = t.mem := rfl

private theorem store_memory (base physical : Address) (t s : Machine) (mem : t.mem = s.mem) :
    (stored base physical 0 t).mem = (patchWord s physical 0).mem := by
  change (patchWord (prepared base 8 t) physical 0).mem = _
  exact patchWord_mem_congr _ _ _ _ mem

private theorem add_step {p : Placement} {base input stop : Address}
    {i : Fin 11} {s t final : Machine} {tail : List Observation}
    (step : ClosedSingle p base input input stop i s t)
    (event : observe base (siteAt i) s = publicEvent base input input i)
    (run : ClosedExecution base stop (PeerSafe p base input input stop) t tail final) :
    ClosedExecution base stop (PeerSafe p base input input stop) s
      (publicEvent base input input i :: tail) final := by
  rw [← event]
  exact step.cons run

set_option maxHeartbeats 350000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input stop : Address}
    (b : Boundary p s base input input stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input input stop) s
      (publicTrace base input input (decide (release p s input))) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (if release p s input then (patchWord s (p.physical input) 0).mem else s.mem) := by
  let f := field p s input 8
  let pcount := field p s input 312
  let m := field p s input 288
  let fan := field p s input 296
  let fp := f ||| pcount
  let fpm := fp ||| m
  let all := fpm ||| fan
  let t0 := s
  have stable0 : Stable p s t0 := Stable.refl p s
  have pc0 : t0.regs.get? .PC = some (sitePC base 0) := entry
  have input0 : t0.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t0, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
  let t1 := writeAdvanced base 0 t0 .x11 f
  have step0 : ClosedSingle p base input input stop 0 t0 t1 :=
    closed_load b stable0 rfl imageHere 0 pc0 input0 8 (by decide)
      .flags (address_aligned input b.inputAligned 8 8 (.inr rfl) (by decide))
      rfl (.Regidx 11) .x11 (by decide) rfl rfl (fun _ _ => rfl)
  have event0 : observe base (siteAt 0) t0 = publicEvent base input input 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 8#64, 8)) (t0.regs.get? .x10)) = _
    rw [input0]; rfl
  have stable1 : Stable p s t1 := stable_write stable0 _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]; exact read_put _ _ _
  have input1 : t1.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t0, t1, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
  let t2 := writeAdvanced base 1 t1 .x12 pcount
  have step1 : ClosedSingle p base input input stop 1 t1 t2 :=
    closed_load b stable1 rfl imageHere 1 pc1 input1 312 (by decide)
      .peers (address_aligned input b.inputAligned 312 8 (.inr rfl) (by decide))
      rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
  have event1 : observe base (siteAt 1) t1 = publicEvent base input input 1 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 312#64, 8)) (t1.regs.get? .x10)) = _
    rw [input1]; rfl
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]; exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x11 fp
  have step2 : ClosedSingle p base input input stop 2 t2 t3 := by
    apply closed_write b stable2 imageHere 2 pc2 .x11 fp (by decide)
    intro u regs
    apply ShellRoom.RISCV64.execute_or (x := f) (y := pcount)
    · exact readX11 _ _ (by rw [regs]; simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · rfl
  have event2 : observe base (siteAt 2) t2 = publicEvent base input input 2 := rfl
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]; exact read_put _ _ _
  have input3 : t3.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t0, t1, t2, t3, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
  let t4 := writeAdvanced base 3 t3 .x12 m
  have step3 : ClosedSingle p base input input stop 3 t3 t4 :=
    closed_load b stable3 rfl imageHere 3 pc3 input3 288 (by decide)
      .mesh (address_aligned input b.inputAligned 288 8 (.inr rfl) (by decide))
      rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
  have event3 : observe base (siteAt 3) t3 = publicEvent base input input 3 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 288#64, 8)) (t3.regs.get? .x10)) = _
    rw [input3]; rfl
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]; exact read_put _ _ _
  let t5 := writeAdvanced base 4 t4 .x11 fpm
  have step4 : ClosedSingle p base input input stop 4 t4 t5 := by
    apply closed_write b stable4 imageHere 4 pc4 .x11 fpm (by decide)
    intro u regs
    apply ShellRoom.RISCV64.execute_or (x := fp) (y := m)
    · exact readX11 _ _ (by rw [regs]; simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · rfl
  have event4 : observe base (siteAt 4) t4 = publicEvent base input input 4 := rfl
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]; exact read_put _ _ _
  have input5 : t5.regs.get? .x10 = some input := by
    simpa (disch := decide) only [t0, t1, t2, t3, t4, t5, writeAdvanced, finishAt, prepared, read_put_other] using inputArg
  let t6 := writeAdvanced base 5 t5 .x12 fan
  have step5 : ClosedSingle p base input input stop 5 t5 t6 :=
    closed_load b stable5 rfl imageHere 5 pc5 input5 296 (by decide)
      .fanout (address_aligned input b.inputAligned 296 8 (.inr rfl) (by decide))
      rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
  have event5 : observe base (siteAt 5) t5 = publicEvent base input input 5 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 296#64, 8)) (t5.regs.get? .x10)) = _
    rw [input5]; rfl
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]; exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x11 all
  have step6 : ClosedSingle p base input input stop 6 t6 t7 := by
    apply closed_write b stable6 imageHere 6 pc6 .x11 all (by decide)
    intro u regs
    apply ShellRoom.RISCV64.execute_or (x := fpm) (y := fan)
    · exact readX11 _ _ (by rw [regs]; simp (disch := decide) only [t6, t5, t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · exact readX12 _ _ (by rw [regs]; simp (disch := decide) only [t6, t5, t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    · rfl
  have event6 : observe base (siteAt 6) t6 = publicEvent base input input 6 := rfl
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]; exact read_put _ _ _

  have test : all = 0#64 ↔ release p s input := gate f pcount m fan
  have branch := closed_control b stable7 imageHere 7 pc7 (decide (all ≠ 0#64))
    (sitePC base 9) (by
      intro u regs profile
      have ran := VarintGet.RISCV64.execute_bne u (sitePC base 7) all 0 (.Regidx 11) (.Regidx 0)
        6 (sitePC base 9)
        (by rw [regs]; simpa [prepared, read_put_other _ _ _ _ (by decide : .PC ≠ .nextPC)] using pc7)
        (readX11 _ _ (by rw [regs]; simp (disch := decide) only [t7, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
        rfl
        (by change base + 20 + 6 = base + 26; rw [BitVec.add_assoc]; rfl)
        (VarintLength.RISCV64.aligned_offset base b.even 26 (by decide)) profile.1
      simpa using ran)
  have event7 : observe base (siteAt 7) t7 = publicEvent base input input 7 := rfl
  by_cases clears : release p s input
  · have takes : decide (all ≠ 0#64) = false :=
      decide_eq_false (fun nonzero => nonzero (test.mpr clears))
    rw [takes, if_neg Bool.noConfusion] at branch
    let t8 := fallthrough base 7 t7
    have stable8 : Stable p s t8 := stable_fallthrough stable7 _ _
    have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
      rw [← next_pc base 7 8 (by decide)]; exact read_put _ _ _
    have input8 : t8.regs.get? .x10 = some input := by
      simpa (disch := decide) only [t8, fallthrough, t7, t6, t5, t4, t3, t2, t1, t0,
        writeAdvanced, finishAt, prepared, read_put_other] using inputArg
    let t9 := stored base (p.physical input) 0 t8
    have step8 : ClosedSingle p base input input stop 8 t8 t9 := closed_store b stable8 imageHere pc8 input8
    have stable9 : Stable p s t9 := (stable_patch b (stable8.put .nextPC _ rfl) 0).put .PC _ rfl
    have image9 : ImageMapped (p.view t9) base := image_patched (t := prepared base 8 t8) b imageHere 0
    have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
      rw [← next_pc base 8 9 (by decide)]; exact read_put _ _ _
    have event8 : observe base (siteAt 8) t8 = publicEvent base input input 8 := by
      change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t8.regs.get? .x10)) = _
      rw [input8, Option.map_some, BitVec.add_zero]; rfl
    let t10 := writeAdvanced base 9 t9 .x10 0#64
    have step9 : ClosedSingle p base input input stop 9 t9 t10 :=
      closed_write b stable9 image9 9 pc9 .x10 0#64 (by decide) (fun _ _ => rfl)
    have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
    have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
      rw [← next_pc base 9 10 (by decide)]; exact read_put _ _ _
    have image10 : ImageMapped (p.view t10) base :=
      write_image (t := t9) image9
    let final := jumpAdvanced base 10 t10 stop
    have step10 : ClosedSingle p base input input stop 10 t10 final :=
      closed_return b stable10 image10 10 pc10 rfl ((stable10.1.registers .x1 rfl).trans link)
    have event9 : observe base (siteAt 9) t9 = publicEvent base input input 9 := rfl
    have event10 : observe base (siteAt 10) t10 = publicEvent base input input 10 := rfl
    have done : ClosedExecution base stop (PeerSafe p base input input stop) final [] final :=
      ClosedExecution.done final (read_put _ _ _)
    have r10 : ClosedExecution base stop (PeerSafe p base input input stop) t10
        (([10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step10 event10 done
    have r9 : ClosedExecution base stop (PeerSafe p base input input stop) t9
        (([9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step9 event9 r10
    have r8 : ClosedExecution base stop (PeerSafe p base input input stop) t8
        (([8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step8 event8 r9
    have r7 : ClosedExecution base stop (PeerSafe p base input input stop) t7
        (([7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step branch event7 r8
    have r6 : ClosedExecution base stop (PeerSafe p base input input stop) t6
        (([6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step6 event6 r7
    have r5 : ClosedExecution base stop (PeerSafe p base input input stop) t5
        (([5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step5 event5 r6
    have r4 : ClosedExecution base stop (PeerSafe p base input input stop) t4
        (([4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step4 event4 r5
    have r3 : ClosedExecution base stop (PeerSafe p base input input stop) t3
        (([3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step3 event3 r4
    have r2 : ClosedExecution base stop (PeerSafe p base input input stop) t2
        (([2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step2 event2 r3
    have r1 : ClosedExecution base stop (PeerSafe p base input input stop) t1
        (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step1 event1 r2
    have r0 : ClosedExecution base stop (PeerSafe p base input input stop) t0
        (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step0 event0 r1
    have pathEq : decide (release p s input) = true := decide_eq_true clears
    have memoryEq : (if release p s input then (patchWord s (p.physical input) 0).mem else s.mem) =
      (patchWord s (p.physical input) 0).mem := if_pos clears
    rw [pathEq, memoryEq]
    refine ⟨final, r0, stable_branch stable10 _ _ _, ?_, ?_⟩
    · exact tail_status base stop t9
    · exact (tail_memory base stop t9).trans (store_memory base (p.physical input) t8 s rfl)
  · have takes : decide (all ≠ 0#64) = true :=
      decide_eq_true (mt test.mp clears)
    rw [takes, if_pos rfl] at branch
    let t8 := jumpAdvanced base 7 t7 (sitePC base 9)
    have stable8 : Stable p s t8 := stable_branch stable7 _ _ _
    let t9 := t8
    have stable9 : Stable p s t9 := stable8
    have pc9 : t9.regs.get? .PC = some (sitePC base 9) := read_put _ _ _
    have image9 : ImageMapped (p.view t9) base := imageHere
    let t10 := writeAdvanced base 9 t9 .x10 0#64
    have step9 : ClosedSingle p base input input stop 9 t9 t10 :=
      closed_write b stable9 image9 9 pc9 .x10 0#64 (by decide) (fun _ _ => rfl)
    have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
    have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
      rw [← next_pc base 9 10 (by decide)]; exact read_put _ _ _
    have image10 : ImageMapped (p.view t10) base :=
      write_image (t := t9) image9
    let final := jumpAdvanced base 10 t10 stop
    have step10 : ClosedSingle p base input input stop 10 t10 final :=
      closed_return b stable10 image10 10 pc10 rfl ((stable10.1.registers .x1 rfl).trans link)
    have event9 : observe base (siteAt 9) t9 = publicEvent base input input 9 := rfl
    have event10 : observe base (siteAt 10) t10 = publicEvent base input input 10 := rfl
    have done : ClosedExecution base stop (PeerSafe p base input input stop) final [] final :=
      ClosedExecution.done final (read_put _ _ _)
    have r10 : ClosedExecution base stop (PeerSafe p base input input stop) t10
        (([10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step10 event10 done
    have r9 : ClosedExecution base stop (PeerSafe p base input input stop) t9
        (([9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step9 event9 r10
    have r7 : ClosedExecution base stop (PeerSafe p base input input stop) t7
        (([7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step branch event7 r9
    have r6 : ClosedExecution base stop (PeerSafe p base input input stop) t6
        (([6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step6 event6 r7
    have r5 : ClosedExecution base stop (PeerSafe p base input input stop) t5
        (([5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step5 event5 r6
    have r4 : ClosedExecution base stop (PeerSafe p base input input stop) t4
        (([4, 5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step4 event4 r5
    have r3 : ClosedExecution base stop (PeerSafe p base input input stop) t3
        (([3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step3 event3 r4
    have r2 : ClosedExecution base stop (PeerSafe p base input input stop) t2
        (([2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step2 event2 r3
    have r1 : ClosedExecution base stop (PeerSafe p base input input stop) t1
        (([1, 2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step1 event1 r2
    have r0 : ClosedExecution base stop (PeerSafe p base input input stop) t0
        (([0, 1, 2, 3, 4, 5, 6, 7, 9, 10] : List (Fin 11)).map (publicEvent base input input)) final :=
      add_step step0 event0 r1
    have pathEq : decide (release p s input) = false := decide_eq_false clears
    have memoryEq : (if release p s input then (patchWord s (p.physical input) 0).mem else s.mem) =
      s.mem := if_neg clears
    rw [pathEq, memoryEq]
    refine ⟨final, r0, stable_branch stable10 _ _ _, ?_, ?_⟩
    · exact tail_status base stop t9
    · exact tail_memory base stop t9

end Libp2p.TopicTidy.RISCV64
