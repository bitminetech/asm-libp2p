import Proofs.ShellPollEventsRISCV64Locality
import Proofs.ShellSizeRISCV64Steps

namespace Libp2p.ShellPollEvents.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 7)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX10 (s : Machine) (x : Address) (known : s.regs.get? .x10 = some x) :
    (rX_bits (.Regidx 10)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 x known]

private theorem readX11 (s : Machine) (x : Address) (known : s.regs.get? .x11 = some x) :
    (rX_bits (.Regidx 11)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 x known]

set_option maxHeartbeats 3000000 in
theorem invoke {p : Placement} {s : Machine} {base input array output stop : Address}
    (b : Boundary p s base input array output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (arg : s.regs.get? .x10 = some input) (arr : s.regs.get? .x11 = some array)
    (out : s.regs.get? .x12 = some output) (link : s.regs.get? .x1 = some stop) :
    let field := fieldAddress p s input array
    ∃ final, ClosedExecution base stop (PeerSafe p base input field output) s
      (publicTrace base input field output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) ((fieldWord p s input array).setWidth 64)).mem := by
  let field := fieldAddress p s input array
  let word := indexWord p s input
  let scaled := word <<< (3 : Nat)
  let value := (fieldWord p s input array).setWidth 64
  let t1 := writeAdvanced base 0 s .x10 word
  have stable1 : Stable p s t1 := stable_write (Stable.refl p s) _ _ _ _ rfl
  have step0 : ClosedSingle p base input field output stop 0 s t1 :=
    closed_index b imageHere arg entry
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x10 scaled
  have step1 : ClosedSingle p base input field output stop 1 t1 t2 :=
    closed_write b stable1 imageHere 1 pc1 .x10 scaled (by decide) (fun m regs =>
      execute_shift_left m word (by
        rw [regs]
        simp (disch := decide) only [t1, writeAdvanced, finishAt, prepared, read_put, read_put_other]))
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x11 (array + scaled)
  have step2 : ClosedSingle p base input field output stop 2 t2 t3 := by
    apply closed_write b stable2 imageHere 2 pc2 .x11 (array + scaled) (by decide)
    intro m regs
    apply Libp2p.ShellSize.RISCV64.execute_add (x := array) (y := scaled)
    · apply readX11
      rw [regs]
      simpa (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other] using arr
    · apply readX10
      rw [regs]
      simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have ptr3 : t3.regs.get? .x11 = some (array + scaled) := by
    simp (disch := decide) only [t3, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  let t4 := writeAdvanced base 3 t3 .x10 value
  have step3 : ClosedSingle p base input field output stop 3 t3 t4 :=
    closed_field b stable3 rfl imageHere ptr3 pc3
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  have value4 : t4.regs.get? .x10 = some value := by
    simp (disch := decide) only [t4, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have out4 := (stable4.1.registers .x12 rfl).trans out
  let t5 := stored base (p.physical output) value t4
  have step4 : ClosedSingle p base input field output stop 4 t4 t5 :=
    closed_store b stable4 imageHere pc4 out4 value value4
  have stable5 : Stable p s t5 := (stable_patch b (stable4.put .nextPC _ rfl) value).put .PC _ rfl
  have image5 : ImageMapped (p.view t5) base := image_patched (t := prepared base 4 t4) b imageHere value
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x10 0#64
  have step5 : ClosedSingle p base input field output stop 5 t5 t6 :=
    closed_write b stable5 image5 5 pc5 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 6 t6 stop
  have step6 : ClosedSingle p base input field output stop 6 t6 final :=
    closed_return b stable6 image5 6 pc6 rfl ((stable6.1.registers .x1 rfl).trans link)
  have replay := step0.cons (step1.cons (step2.cons
    (step3.cons (step4.cons (step5.cons (step6.cons (ClosedExecution.done final (read_put _ _ _))))))))
  have e0 : observe base (siteAt 0) s = publicEvent base input field output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (s.regs.get? .x10)) = _
    rw [arg, Option.map_some, BitVec.add_zero]
    rfl
  have e3 : observe base (siteAt 3) t3 = publicEvent base input field output 3 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 6#64, 2)) (t3.regs.get? .x11)) = _
    rw [ptr3]
    rfl
  have e4 : observe base (siteAt 4) t4 = publicEvent base input field output 4 := by
    change Observation.mk _ _ (Option.map (fun a => (a, 8)) (t4.regs.get? .x12)) = _
    rw [out4]
    rfl
  rw [e0, e3, e4] at replay
  refine ⟨final, replay, stable_branch stable6 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t6, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 4 t4) s _ _ rfl

end Libp2p.ShellPollEvents.RISCV64
