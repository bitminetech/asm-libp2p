import Proofs.QReasonRISCV64Locality
import Reference.QReason

namespace Libp2p.QReason.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 14)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem finish {p : Placement} {s t11 : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (imageHere : ImageMapped (p.view s) base)
    (stable11 : Stable p s t11) (pc11 : t11.regs.get? .PC = some (sitePC base 11))
    (unwritten : t11.mem = s.mem) (out : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) (value : Address)
    (known : t11.regs.get? .x13 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) t11
        ([11, 12, 13].map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t12 := stored base (p.physical output) value t11
  have step11 : ClosedSingle p base input output stop 11 t11 t12 :=
    closed_store b stable11 (MemStable.image unwritten imageHere) pc11
      (by simpa only [stable11.1.registers .x11 (by decide)] using out)
      value known
  have stable12 : Stable p s t12 :=
    ((stable_patch b (stable11.put .nextPC _ rfl) value).put .PC _ rfl)
  have storedImage : ImageMapped (p.view t12) base := image_patched b (MemStable.image unwritten imageHere) value
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced base 12 t12 .x10 0#64
  have step12 : ClosedSingle p base input output stop 12 t12 t13 := by
    apply closed_write b stable12 (MemStable.image rfl storedImage) 12 pc12 .x10 0#64 (by decide)
    exact fun m _ => scalar_12 m
  have stable13 : Stable p s t13 := stable_write stable12 _ _ _ _ rfl
  have pc13 : t13.regs.get? .PC = some (sitePC base 13) := by
    rw [← next_pc base 12 13 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 13 t13 stop
  have step13 : ClosedSingle p base input output stop 13 t13 final :=
    closed_return b stable13 (MemStable.image rfl storedImage) 13 pc13 rfl
      ((stable13.1.registers .x1 rfl).trans link)
  have mem : final.mem = (patchWord s (p.physical output) value).mem := by
    change (patchWord (prepared base 11 t11) (p.physical output) value).mem = _
    exact patchWord_mem_congr _ _ _ _ unwritten
  refine ⟨final, ?_, stable_branch stable13 _ _ _, ?_, mem⟩
  · have ptr : t11.regs.get? .x11 = some output := (stable11.1.registers .x11 rfl).trans out
    have observed : observe base (siteAt 11) t11 = publicEvent base input output 11 := by
      change Observation.mk (sitePC base 11) _ ((t11.regs.get? .x11).map (fun p => (p, 8))) = _
      rw [ptr]
      rfl
    have run := step11.cons (step12.cons (step13.cons (ClosedExecution.done final (read_put _ _ _))))
    simpa only [observed] using run
  · simp (disch := decide) only [final, t13, jumpAdvanced, prepared, writeAdvanced, finishAt, read_put_other, read_put]

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 20000 in
theorem invoke {p : Placement} {s : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop)
    (imageHere : ImageMapped (p.view s) base)
    (entry : s.regs.get? .PC = some (sitePC base 0))
    (arg : s.regs.get? .x10 = some input)
    (out : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) s (publicTrace base input output) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (translate (inputWord p s input))).mem := by
  let reason := inputWord p s input
  let peerXor := reason ^^^ 6#64
  let peer := equalBit reason 6
  let limitXor := reason ^^^ 8#64
  let limit := equalBit reason 8
  let limitShift := limit <<< (1 : Nat)
  let sum := peer + limitShift
  let timeoutXor := reason ^^^ 4#64
  let timeout := equalBit reason 4
  let adjusted := sum - timeout
  let encoded := adjusted + 2#64
  let t0 := s
  have stable0 : Stable p s t0 := Stable.refl _ _
  have pc0 : t0.regs.get? .PC = some (sitePC base 0) := entry
  let t1 := writeAdvanced base 0 t0 .x12 reason
  have step0 : ClosedSingle p base input output stop 0 t0 t1 :=
    closed_load_0 b stable0 rfl imageHere arg pc0
  have stable1 : Stable p s t1 := stable_write stable0 _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x13 peerXor
  have step1 : ClosedSingle p base input output stop 1 t1 t2 := by
    apply closed_write b stable1 (MemStable.image rfl imageHere) 1 pc1 .x13 peerXor (by decide)
    intro m regs
    apply scalar_1 m reason
    · rw [regs]
      simp (disch := decide) only [prepared, t1, writeAdvanced, finishAt, read_put_other, read_put]
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x13 peer
  have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
    apply closed_write b stable2 (MemStable.image rfl imageHere) 2 pc2 .x13 peer (by decide)
    intro m regs
    apply scalar_2 m peerXor
    · rw [regs]
      simp (disch := decide) only [prepared, t2, writeAdvanced, finishAt, read_put_other, read_put]
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced base 3 t3 .x14 limitXor
  have step3 : ClosedSingle p base input output stop 3 t3 t4 := by
    apply closed_write b stable3 (MemStable.image rfl imageHere) 3 pc3 .x14 limitXor (by decide)
    intro m regs
    apply scalar_3 m reason
    · rw [regs]
      simp (disch := decide) only [prepared, t3, t2, t1, writeAdvanced, finishAt, read_put_other, read_put]
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced base 4 t4 .x14 limit
  have step4 : ClosedSingle p base input output stop 4 t4 t5 := by
    apply closed_write b stable4 (MemStable.image rfl imageHere) 4 pc4 .x14 limit (by decide)
    intro m regs
    apply scalar_4 m limitXor
    · rw [regs]
      simp (disch := decide) only [prepared, t4, writeAdvanced, finishAt, read_put_other, read_put]
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x14 limitShift
  have step5 : ClosedSingle p base input output stop 5 t5 t6 := by
    apply closed_write b stable5 (MemStable.image rfl imageHere) 5 pc5 .x14 limitShift (by decide)
    intro m regs
    apply scalar_5 m limit
    · rw [regs]
      simp (disch := decide) only [prepared, t5, writeAdvanced, finishAt, read_put_other, read_put]
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x13 sum
  have step6 : ClosedSingle p base input output stop 6 t6 t7 := by
    apply closed_write b stable6 (MemStable.image rfl imageHere) 6 pc6 .x13 sum (by decide)
    intro m regs
    apply scalar_6 m peer limitShift
    · rw [regs]
      simp (disch := decide) only [prepared, t6, t5, t4, t3, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t6, writeAdvanced, finishAt, read_put_other, read_put]
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced base 7 t7 .x14 timeoutXor
  have step7 : ClosedSingle p base input output stop 7 t7 t8 := by
    apply closed_write b stable7 (MemStable.image rfl imageHere) 7 pc7 .x14 timeoutXor (by decide)
    intro m regs
    apply scalar_7 m reason
    · rw [regs]
      simp (disch := decide) only [prepared, t7, t6, t5, t4, t3, t2, t1, writeAdvanced, finishAt, read_put_other, read_put]
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced base 8 t8 .x14 timeout
  have step8 : ClosedSingle p base input output stop 8 t8 t9 := by
    apply closed_write b stable8 (MemStable.image rfl imageHere) 8 pc8 .x14 timeout (by decide)
    intro m regs
    apply scalar_8 m timeoutXor
    · rw [regs]
      simp (disch := decide) only [prepared, t8, writeAdvanced, finishAt, read_put_other, read_put]
  have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced base 9 t9 .x13 adjusted
  have step9 : ClosedSingle p base input output stop 9 t9 t10 := by
    apply closed_write b stable9 (MemStable.image rfl imageHere) 9 pc9 .x13 adjusted (by decide)
    intro m regs
    apply scalar_9 m sum timeout
    · rw [regs]
      simp (disch := decide) only [prepared, t9, t8, t7, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t9, writeAdvanced, finishAt, read_put_other, read_put]
  have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced base 10 t10 .x13 encoded
  have step10 : ClosedSingle p base input output stop 10 t10 t11 := by
    apply closed_write b stable10 (MemStable.image rfl imageHere) 10 pc10 .x13 encoded (by decide)
    intro m regs
    apply scalar_10 m adjusted
    · rw [regs]
      simp (disch := decide) only [prepared, t10, writeAdvanced, finishAt, read_put_other, read_put]
  have stable11 : Stable p s t11 := stable_write stable10 _ _ _ _ rfl
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  have result : t11.regs.get? .x13 = some encoded := by
    simp (disch := decide) only [t11, writeAdvanced, finishAt, read_put_other, read_put]
  obtain ⟨final, suffix, stableFinal, status, memory⟩ :=
    finish b imageHere stable11 pc11 rfl out link encoded result
  have correct : encoded = translate reason := arithmetic_eq reason
  have mem : final.mem = (patchWord s (p.physical output) (translate reason)).mem :=
    memory.trans (congrArg (fun v => (patchWord s (p.physical output) v).mem) correct)
  refine ⟨final, ?_, stableFinal, status, mem⟩
  · have run11 := suffix
    have run10 := step10.cons run11
    have run9 := step9.cons run10
    have run8 := step8.cons run9
    have run7 := step7.cons run8
    have run6 := step6.cons run7
    have run5 := step5.cons run6
    have run4 := step4.cons run5
    have run3 := step3.cons run4
    have run2 := step2.cons run3
    have run1 := step1.cons run2
    have run0 := step0.cons run1
    have trace0 : observe base (siteAt 0) t0 = publicEvent base input output 0 := by
      change Observation.mk (sitePC base 0) _ ((s.regs.get? .x10).map (fun p => (p, 8))) = _
      rw [arg]
      rfl
    simpa only [trace0] using run0

end Libp2p.QReason.RISCV64
