import Proofs.ShellPollSetRISCV64Locality
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellPollSet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 10)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX12 (s : Machine) (x : Address) (known : s.regs.get? .x12 = some x) :
    (rX_bits (.Regidx 12)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x known]

private theorem readX13 (s : Machine) (x : Address) (known : s.regs.get? .x13 = some x) :
    (rX_bits (.Regidx 13)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 x known]

set_option maxHeartbeats 5000000 in
theorem invoke {p : Placement} {s : Machine} {base socket events index array stop : Address}
    (b : Boundary p s base socket events index array stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (socketArg : s.regs.get? .x10 = some socket) (eventsArg : s.regs.get? .x11 = some events)
    (indexArg : s.regs.get? .x12 = some index) (arrayArg : s.regs.get? .x13 = some array)
    (link : s.regs.get? .x1 = some stop) :
    let slot := record p s index array
    ∃ final, ClosedExecution base stop (PeerSafe p base socket events index slot) s
      (publicTrace base socket events index slot) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical slot) (packed (socketWord p s socket) (eventWord p s events))).mem := by
  let slot := record p s index array
  let word := indexWord p s index
  let scaled := word <<< (3 : Nat)
  let fd := (socketWord p s socket).setWidth 64
  let mask := (eventWord p s events).setWidth 64
  let shifted := mask <<< (32 : Nat)
  let value := packed (socketWord p s socket) (eventWord p s events)
  let t1 := writeAdvanced base 0 s .x12 word
  have step0 : ClosedSingle p base socket events index slot stop 0 s t1 :=
    closed_index b imageHere indexArg entry
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x12 scaled
  have step1 : ClosedSingle p base socket events index slot stop 1 t1 t2 :=
    closed_write b stable1 imageHere 1 pc1 .x12 scaled (by decide) (fun m regs =>
      execute_shift_left m word (by
        rw [regs]
        simp (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x13 slot
  have step2 : ClosedSingle p base socket events index slot stop 2 t2 t3 := by
    apply closed_write b stable2 imageHere 2 pc2 .x13 slot (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_add (x := array) (y := scaled)
    · apply readX13
      rw [regs]
      simpa (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other] using arrayArg
    · apply readX12
      rw [regs]
      simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have socket3 : t3.regs.get? .x10 = some socket := by
    simpa (disch := decide) only [t3, t2, t1, writeAdvanced, finishAt, prepared, read_put_other] using socketArg
  let t4 := writeAdvanced base 3 t3 .x10 fd
  have step3 : ClosedSingle p base socket events index slot stop 3 t3 t4 :=
    closed_socket b stable3 rfl imageHere socket3 pc3
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have events4 : t4.regs.get? .x11 = some events := by
    simpa (disch := decide) only [t4, t3, t2, t1, writeAdvanced, finishAt, prepared, read_put_other] using eventsArg
  let t5 := writeAdvanced base 4 t4 .x11 mask
  have step4 : ClosedSingle p base socket events index slot stop 4 t4 t5 :=
    closed_events b stable4 rfl imageHere events4 pc4
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x11 shifted
  have step5 : ClosedSingle p base socket events index slot stop 5 t5 t6 :=
    closed_write b stable5 imageHere 5 pc5 .x11 shifted (by decide) (fun m regs =>
      execute_shift_events m mask (by
        rw [regs]
        simp (disch := decide) only [t5, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x10 value
  have step6 : ClosedSingle p base socket events index slot stop 6 t6 t7 := by
    apply closed_write b stable6 imageHere 6 pc6 .x10 value (by decide)
    intro m regs
    have instr := execute_or m fd shifted (by
        rw [regs]
        simp (disch := decide) only [t6, t5, t4, writeAdvanced, finishAt, prepared, read_put, read_put_other])
      (by
        rw [regs]
        simp (disch := decide) only [t6, writeAdvanced, finishAt, prepared, read_put, read_put_other])
    simpa only [fd, shifted, mask, packed_or, value, packed] using instr
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  have ptr7 : t7.regs.get? .x13 = some slot := by
    simp (disch := decide) only [t7, t6, t5, t4, t3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have value7 : t7.regs.get? .x10 = some value := by
    simp (disch := decide) only [t7, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  let t8 := stored base (p.physical slot) value t7
  have step7 : ClosedSingle p base socket events index slot stop 7 t7 t8 :=
    closed_store b stable7 imageHere pc7 ptr7 value value7
  have stable8 : Stable p s t8 := (stable_patch b (stable7.put .nextPC _ rfl) value).put .PC _ rfl
  have image8 : ImageMapped (p.view t8) base := image_patched (t := prepared base 7 t7) b imageHere value
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced base 8 t8 .x10 0#64
  have step8 : ClosedSingle p base socket events index slot stop 8 t8 t9 :=
    closed_write b stable8 image8 8 pc8 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 9 t9 stop
  have step9 : ClosedSingle p base socket events index slot stop 9 t9 final :=
    closed_return b stable9 image8 9 pc9 rfl ((stable9.1.registers .x1 rfl).trans link)
  have replay := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons
    (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons
      (ClosedExecution.done final (read_put _ _ _)))))))))))
  have e0 : observe base (siteAt 0) s = publicEvent base socket events index slot 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (s.regs.get? .x12)) = _
    rw [indexArg, Option.map_some, BitVec.add_zero]
    rfl
  have e3 : observe base (siteAt 3) t3 = publicEvent base socket events index slot 3 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 4)) (t3.regs.get? .x10)) = _
    rw [socket3, Option.map_some, BitVec.add_zero]
    rfl
  have e4 : observe base (siteAt 4) t4 = publicEvent base socket events index slot 4 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 2)) (t4.regs.get? .x11)) = _
    rw [events4, Option.map_some, BitVec.add_zero]
    rfl
  have e7 : observe base (siteAt 7) t7 = publicEvent base socket events index slot 7 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t7.regs.get? .x13)) = _
    rw [ptr7, Option.map_some, BitVec.add_zero]
    rfl
  rw [e0, e3, e4, e7] at replay
  refine ⟨final, replay, stable_branch stable9 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t9, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 7 t7) s _ _ rfl

end Libp2p.ShellPollSet.RISCV64
