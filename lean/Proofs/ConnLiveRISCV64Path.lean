import Proofs.ConnLiveRISCV64Locality
import Proofs.ShellSizeRISCV64Steps
import Proofs.RoomRISCV64Steps

namespace Libp2p.ConnLive.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 6)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem readX12 (s : Machine) (x : Address) (known : s.regs.get? .x12 = some x) :
    (rX_bits (.Regidx 12)).run s = .ok x s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 x known]

private theorem compare_handler (m : Machine) (v : Address)
    (read : m.regs.get? .x12 = some v) :
    (executeScalar (siteAt 2).scalar).run m =
      .ok (.Retire_Success ()) (put m .x12 (Room.RISCV64.borrow v 4)) := by
  apply Room.RISCV64.execute_sltiu (value := v)
  · exact readX12 m v read
  · rfl

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
private theorem commit_output {p : Placement} {s t10 : Machine} {base input output stop value : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view t10) base)
    (stable10 : Stable p s t10) (mem10 : t10.mem = s.mem)
    (pc10 : t10.regs.get? .PC = some (sitePC base 3))
    (out10 : t10.regs.get? .x11 = some output) (link : s.regs.get? .x1 = some stop)
    (value10 : t10.regs.get? .x12 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) t10
      (([3, 4, 5] : List (Fin 6)).map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t11 := stored base (p.physical output) value t10
  have step10 : ClosedSingle p base input output stop 3 t10 t11 :=
    closed_store b stable10 imageHere pc10 out10 value value10
  have stable11 : Stable p s t11 := (stable_patch b (stable10.put .nextPC _ rfl) value).put .PC _ rfl
  have image11 : ImageMapped (p.view t11) base := image_patched (t := prepared base 3 t10) b imageHere value
  have pc11 : t11.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 4 t11 .x10 0#64
  have step11 : ClosedSingle p base input output stop 4 t11 t12 :=
    closed_write b stable11 image11 4 pc11 .x10 0#64 (by decide) (fun _ _ => rfl)
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 5 t12 stop
  have step12 : ClosedSingle p base input output stop 5 t12 final :=
    closed_return b stable12 image11 5 pc12 rfl ((stable12.1.registers .x1 rfl).trans link)
  have e10 : observe base (siteAt 3) t10 = publicEvent base input output 3 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (t10.regs.get? .x11)) = _
    rw [out10, Option.map_some, BitVec.add_zero]
    rfl
  have replay := step10.cons (step11.cons (step12.cons (ClosedExecution.done final (read_put _ _ _))))
  rw [e10] at replay
  refine ⟨final, replay, stable_branch stable12 _ _ _, ?_, ?_⟩
  · simp (disch := decide) only [final, t12, jumpAdvanced, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  · exact patchWord_mem_congr (prepared base 3 t10) s _ _ mem10

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (inputArg : s.regs.get? .x10 = some input)
    (outputArg : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output stop) s
      (publicTrace base input output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (reference (phase p s input))).mem := by
  let phaseWord := phase p s input
  let offset := phaseWord + (-3)
  let value := reference phaseWord
  have compute : Room.RISCV64.borrow offset 4 = value := by
    simpa only [Room.RISCV64.borrow, offset, value, BitVec.sub_eq_add_neg] using within_word phaseWord
  let first := writeAdvanced base 0 s .x12 phaseWord
  have load : ClosedSingle p base input output stop 0 s first := by
    have step := closed_load b (Stable.refl p s) rfl imageHere 0 entry inputArg 0 (by decide)
      (by simpa using (Borrowed.phase (input := input)))
      (by simpa using b.inputAligned) rfl (.Regidx 12) .x12 (by decide) rfl rfl (fun _ _ => rfl)
    simpa only [first, phaseWord, phase, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using step
  have stable1 : Stable p s first := stable_write (Stable.refl p s) _ _ _ _ rfl
  have pc1 : first.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let second := writeAdvanced base 1 first .x12 offset
  have reduce : ClosedSingle p base input output stop 1 first second := by
    apply closed_write b stable1 imageHere 1 pc1 .x12 offset (by decide)
    intro m regs
    apply ShellSize.RISCV64.execute_addi (value := phaseWord)
    · apply readX12
      rw [regs]
      simp (disch := decide) only [first, writeAdvanced, finishAt, prepared, read_put, read_put_other]
    · rfl
  have stable2 : Stable p s second := stable_write stable1 _ _ _ _ rfl
  have pc2 : second.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let third := writeAdvanced base 2 second .x12 value
  have compare : ClosedSingle p base input output stop 2 second third := by
    apply closed_write b stable2 imageHere 2 pc2 .x12 value (by decide)
    intro m regs
    rw [← compute]
    apply compare_handler
    rw [regs]
    simp (disch := decide) only [second, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  have stable3 : Stable p s third := stable_write stable2 _ _ _ _ rfl
  have pc3 : third.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  have out : third.regs.get? .x11 = some output := (stable3.1.registers .x11 rfl).trans outputArg
  have result : third.regs.get? .x12 = some value := by
    simp (disch := decide) only [third, writeAdvanced, finishAt, prepared, read_put, read_put_other]
  obtain ⟨final, tail, stable, status, mem⟩ :=
    commit_output (t10 := third) b imageHere stable3 rfl pc3 out link result
  have replay := load.cons (reduce.cons (compare.cons tail))
  have e0 : observe base (siteAt 0) s = publicEvent base input output 0 := by
    change Observation.mk _ _ (Option.map (fun a => (a + 0#64, 8)) (s.regs.get? .x10)) = _
    rw [inputArg, Option.map_some, BitVec.add_zero]
    rfl
  rw [e0] at replay
  exact ⟨final, replay, stable, status, mem⟩

end Libp2p.ConnLive.RISCV64
