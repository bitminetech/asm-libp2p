import Proofs.BackoffSecsRISCV64Locality
import Proofs.BackoffSecs

namespace Libp2p.BackoffSecs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr)

private theorem next_pc (base : Address) (i j : Fin 18)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    sequentialTarget base i = sitePC base j := by
  unfold sequentialTarget sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

private theorem round_by_less (ms : Address) :
    quotientWord ms + (if (quotientWord ms * 1000#64).toNat < ms.toNat then 1#64 else 0#64) =
      roundedWord ms := by
  have bound : (quotientWord ms * 1000#64).toNat ≤ ms.toNat := by
    rw [BitVec.toNat_mul, quotientWord_value]
    change (ms.toNat / 1000 * 1000) % 2 ^ 64 ≤ ms.toNat
    have product := Nat.div_mul_le_self ms.toNat 1000
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt product ms.isLt)]
    exact product
  have test : ((quotientWord ms * 1000#64).toNat < ms.toNat) ↔ quotientWord ms * 1000#64 ≠ ms := by
    constructor
    · intro less same
      rw [same] at less
      exact (Nat.lt_irrefl _ less)
    · intro ne
      exact Nat.lt_of_le_of_ne bound (fun same => ne (BitVec.eq_of_toNat_eq same))
  dsimp only [roundedWord]
  by_cases eq : quotientWord ms * 1000#64 = ms
  · simp [eq]
  · rw [if_pos (test.mpr eq), if_neg eq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem finish {p : Placement} {s t15 : Machine} {base input output stop : Address}
    (b : Boundary p s base input output stop) (imageHere : ImageMapped (p.view s) base)
    (stable15 : Stable p s t15) (pc15 : t15.regs.get? .PC = some (sitePC base 15))
    (unwritten : t15.mem = s.mem) (out : s.regs.get? .x11 = some output)
    (link : s.regs.get? .x1 = some stop) (value : Address)
    (known : t15.regs.get? .x6 = some value) :
    ∃ final, ClosedExecution base stop (PeerSafe p base input output) t15
        ([15, 16, 17].map (publicEvent base input output)) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) value).mem := by
  let t16 := stored base (p.physical output) value t15
  have step15 : ClosedSingle p base input output stop 15 t15 t16 :=
    closed_store b stable15 (MemStable.image unwritten imageHere) pc15
      (by simpa only [stable15.1.registers .x11 (by decide)] using out)
      value known
  have stable16 : Stable p s t16 :=
    ((stable_patch b (stable15.put .nextPC _ rfl) value).put .PC _ rfl)
  have storedImage : ImageMapped (p.view t16) base := image_patched b (MemStable.image unwritten imageHere) value
  have pc16 : t16.regs.get? .PC = some (sitePC base 16) := by
    rw [← next_pc base 15 16 (by decide)]
    exact read_put _ _ _
  let t17 := writeAdvanced base 16 t16 .x10 0#64
  have step16 : ClosedSingle p base input output stop 16 t16 t17 := by
    apply closed_write b stable16 (MemStable.image rfl storedImage) 16 pc16 .x10 0#64 (by decide)
    exact fun m _ => scalar_16 m
  have stable17 : Stable p s t17 := stable_write stable16 _ _ _ _ rfl
  have pc17 : t17.regs.get? .PC = some (sitePC base 17) := by
    rw [← next_pc base 16 17 (by decide)]
    exact read_put _ _ _
  let final := jumpAdvanced base 17 t17 stop
  have step17 : ClosedSingle p base input output stop 17 t17 final :=
    closed_return b stable17 (MemStable.image rfl storedImage) 17 pc17 rfl
      ((stable17.1.registers .x1 rfl).trans link)
  have mem : final.mem = (patchWord s (p.physical output) value).mem := by
    change (patchWord (prepared base 15 t15) (p.physical output) value).mem = _
    exact patchWord_mem_congr _ _ _ _ unwritten
  refine ⟨final, ?_, stable_branch stable17 _ _ _, ?_, mem⟩
  · have ptr : t15.regs.get? .x11 = some output := (stable15.1.registers .x11 rfl).trans out
    have observed : observe base (siteAt 15) t15 = publicEvent base input output 15 := by
      change Observation.mk (sitePC base 15) _ ((t15.regs.get? .x11).map (fun p => (p, 8))) = _
      rw [ptr]
      rfl
    have run := step15.cons (step16.cons (step17.cons (ClosedExecution.done final (read_put _ _ _))))
    simpa only [observed] using run
  · simp (disch := decide) only [final, t17, jumpAdvanced, prepared, writeAdvanced, finishAt, read_put_other, read_put]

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
      final.mem = (patchWord s (p.physical output) (roundedWord (milliseconds p s input))).mem := by
  let ms := milliseconds p s input
  let q := quotientWord ms
  let scaled := q * 1000#64
  let tail := if scaled.toNat < ms.toNat then 1#64 else 0#64
  let k2 : Address := 0x10625000
  let k3 := k2 + (-557 : Address)
  let k4 := k3 <<< (15 : Nat)
  let k5 := k4 + (-1835 : Address)
  let k6 := k5 <<< (18 : Nat)
  let k7 := k6 + (-2048 : Address)
  let k8 := k7 + (-49 : Address)
  have magic : k8 = BitVec.ofNat 64 reciprocal := by decide +kernel
  let t0 := s
  have stable0 : Stable p s t0 := Stable.refl _ _
  have pc0 : t0.regs.get? .PC = some (sitePC base 0) := entry
  let t1 := writeAdvanced base 0 t0 .x5 ms
  have step0 : ClosedSingle p base input output stop 0 t0 t1 :=
    closed_load_0 b stable0 rfl imageHere arg pc0
  have stable1 : Stable p s t1 := stable_write stable0 _ _ _ _ rfl
  have pc1 : t1.regs.get? .PC = some (sitePC base 1) := by
    rw [← next_pc base 0 1 (by decide)]
    exact read_put _ _ _
  let t2 := writeAdvanced base 1 t1 .x6 (ms >>> (3 : Nat))
  have step1 : ClosedSingle p base input output stop 1 t1 t2 := by
    apply closed_write b stable1 (MemStable.image rfl imageHere) 1 pc1 .x6 (ms >>> (3 : Nat)) (by decide)
    intro m regs
    apply scalar_1 m ms
    · rw [regs]
      simp (disch := decide) only [prepared, t1, writeAdvanced, finishAt, read_put_other, read_put]
  have stable2 : Stable p s t2 := stable_write stable1 _ _ _ _ rfl
  have pc2 : t2.regs.get? .PC = some (sitePC base 2) := by
    rw [← next_pc base 1 2 (by decide)]
    exact read_put _ _ _
  let t3 := writeAdvanced base 2 t2 .x7 k2
  have step2 : ClosedSingle p base input output stop 2 t2 t3 := by
    apply closed_write b stable2 (MemStable.image rfl imageHere) 2 pc2 .x7 k2 (by decide)
    exact fun m _ => scalar_2 m
  have stable3 : Stable p s t3 := stable_write stable2 _ _ _ _ rfl
  have pc3 : t3.regs.get? .PC = some (sitePC base 3) := by
    rw [← next_pc base 2 3 (by decide)]
    exact read_put _ _ _
  let t4 := writeAdvanced base 3 t3 .x7 k3
  have step3 : ClosedSingle p base input output stop 3 t3 t4 := by
    apply closed_write b stable3 (MemStable.image rfl imageHere) 3 pc3 .x7 k3 (by decide)
    intro m regs
    apply scalar_3 m k2
    · rw [regs]
      simp (disch := decide) only [prepared, t3, writeAdvanced, finishAt, read_put_other, read_put]
  have stable4 : Stable p s t4 := stable_write stable3 _ _ _ _ rfl
  have pc4 : t4.regs.get? .PC = some (sitePC base 4) := by
    rw [← next_pc base 3 4 (by decide)]
    exact read_put _ _ _
  let t5 := writeAdvanced base 4 t4 .x7 k4
  have step4 : ClosedSingle p base input output stop 4 t4 t5 := by
    apply closed_write b stable4 (MemStable.image rfl imageHere) 4 pc4 .x7 k4 (by decide)
    intro m regs
    apply scalar_4 m k3
    · rw [regs]
      simp (disch := decide) only [prepared, t4, writeAdvanced, finishAt, read_put_other, read_put]
  have stable5 : Stable p s t5 := stable_write stable4 _ _ _ _ rfl
  have pc5 : t5.regs.get? .PC = some (sitePC base 5) := by
    rw [← next_pc base 4 5 (by decide)]
    exact read_put _ _ _
  let t6 := writeAdvanced base 5 t5 .x7 k5
  have step5 : ClosedSingle p base input output stop 5 t5 t6 := by
    apply closed_write b stable5 (MemStable.image rfl imageHere) 5 pc5 .x7 k5 (by decide)
    intro m regs
    apply scalar_5 m k4
    · rw [regs]
      simp (disch := decide) only [prepared, t5, writeAdvanced, finishAt, read_put_other, read_put]
  have stable6 : Stable p s t6 := stable_write stable5 _ _ _ _ rfl
  have pc6 : t6.regs.get? .PC = some (sitePC base 6) := by
    rw [← next_pc base 5 6 (by decide)]
    exact read_put _ _ _
  let t7 := writeAdvanced base 6 t6 .x7 k6
  have step6 : ClosedSingle p base input output stop 6 t6 t7 := by
    apply closed_write b stable6 (MemStable.image rfl imageHere) 6 pc6 .x7 k6 (by decide)
    intro m regs
    apply scalar_6 m k5
    · rw [regs]
      simp (disch := decide) only [prepared, t6, writeAdvanced, finishAt, read_put_other, read_put]
  have stable7 : Stable p s t7 := stable_write stable6 _ _ _ _ rfl
  have pc7 : t7.regs.get? .PC = some (sitePC base 7) := by
    rw [← next_pc base 6 7 (by decide)]
    exact read_put _ _ _
  let t8 := writeAdvanced base 7 t7 .x7 k7
  have step7 : ClosedSingle p base input output stop 7 t7 t8 := by
    apply closed_write b stable7 (MemStable.image rfl imageHere) 7 pc7 .x7 k7 (by decide)
    intro m regs
    apply scalar_7 m k6
    · rw [regs]
      simp (disch := decide) only [prepared, t7, writeAdvanced, finishAt, read_put_other, read_put]
  have stable8 : Stable p s t8 := stable_write stable7 _ _ _ _ rfl
  have pc8 : t8.regs.get? .PC = some (sitePC base 8) := by
    rw [← next_pc base 7 8 (by decide)]
    exact read_put _ _ _
  let t9 := writeAdvanced base 8 t8 .x7 k8
  have step8 : ClosedSingle p base input output stop 8 t8 t9 := by
    apply closed_write b stable8 (MemStable.image rfl imageHere) 8 pc8 .x7 k8 (by decide)
    intro m regs
    apply scalar_8 m k7
    · rw [regs]
      simp (disch := decide) only [prepared, t8, writeAdvanced, finishAt, read_put_other, read_put]
  have stable9 : Stable p s t9 := stable_write stable8 _ _ _ _ rfl
  have pc9 : t9.regs.get? .PC = some (sitePC base 9) := by
    rw [← next_pc base 8 9 (by decide)]
    exact read_put _ _ _
  let t10 := writeAdvanced base 9 t9 .x6 (highProduct (ms >>> (3 : Nat)) (BitVec.ofNat 64 reciprocal))
  have step9 : ClosedSingle p base input output stop 9 t9 t10 := by
    apply closed_write b stable9 (MemStable.image rfl imageHere) 9 pc9 .x6 (highProduct (ms >>> (3 : Nat)) (BitVec.ofNat 64 reciprocal)) (by decide)
    intro m regs
    apply scalar_9 m (ms >>> (3 : Nat)) (BitVec.ofNat 64 reciprocal)
    · rw [regs]
      simp (disch := decide) only [prepared, t9, t8, t7, t6, t5, t4, t3, t2, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t9, writeAdvanced, finishAt, read_put_other, read_put, magic]
  have stable10 : Stable p s t10 := stable_write stable9 _ _ _ _ rfl
  have pc10 : t10.regs.get? .PC = some (sitePC base 10) := by
    rw [← next_pc base 9 10 (by decide)]
    exact read_put _ _ _
  let t11 := writeAdvanced base 10 t10 .x6 q
  have step10 : ClosedSingle p base input output stop 10 t10 t11 := by
    apply closed_write b stable10 (MemStable.image rfl imageHere) 10 pc10 .x6 q (by decide)
    intro m regs
    apply scalar_10 m (highProduct (ms >>> (3 : Nat)) (BitVec.ofNat 64 reciprocal))
    · rw [regs]
      simp (disch := decide) only [prepared, t10, writeAdvanced, finishAt, read_put_other, read_put]
  have stable11 : Stable p s t11 := stable_write stable10 _ _ _ _ rfl
  have pc11 : t11.regs.get? .PC = some (sitePC base 11) := by
    rw [← next_pc base 10 11 (by decide)]
    exact read_put _ _ _
  let t12 := writeAdvanced base 11 t11 .x7 1000#64
  have step11 : ClosedSingle p base input output stop 11 t11 t12 := by
    apply closed_write b stable11 (MemStable.image rfl imageHere) 11 pc11 .x7 1000#64 (by decide)
    exact fun m _ => scalar_11 m
  have stable12 : Stable p s t12 := stable_write stable11 _ _ _ _ rfl
  have pc12 : t12.regs.get? .PC = some (sitePC base 12) := by
    rw [← next_pc base 11 12 (by decide)]
    exact read_put _ _ _
  let t13 := writeAdvanced base 12 t12 .x7 scaled
  have step12 : ClosedSingle p base input output stop 12 t12 t13 := by
    apply closed_write b stable12 (MemStable.image rfl imageHere) 12 pc12 .x7 scaled (by decide)
    intro m regs
    apply scalar_12 m q 1000#64
    · rw [regs]
      simp (disch := decide) only [prepared, t12, t11, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t12, writeAdvanced, finishAt, read_put_other, read_put]
  have stable13 : Stable p s t13 := stable_write stable12 _ _ _ _ rfl
  have pc13 : t13.regs.get? .PC = some (sitePC base 13) := by
    rw [← next_pc base 12 13 (by decide)]
    exact read_put _ _ _
  let t14 := writeAdvanced base 13 t13 .x7 tail
  have step13 : ClosedSingle p base input output stop 13 t13 t14 := by
    apply closed_write b stable13 (MemStable.image rfl imageHere) 13 pc13 .x7 tail (by decide)
    intro m regs
    apply scalar_13 m scaled ms
    · rw [regs]
      simp (disch := decide) only [prepared, t13, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, writeAdvanced, finishAt, read_put_other, read_put]
  have stable14 : Stable p s t14 := stable_write stable13 _ _ _ _ rfl
  have pc14 : t14.regs.get? .PC = some (sitePC base 14) := by
    rw [← next_pc base 13 14 (by decide)]
    exact read_put _ _ _
  let t15 := writeAdvanced base 14 t14 .x6 (q + tail)
  have step14 : ClosedSingle p base input output stop 14 t14 t15 := by
    apply closed_write b stable14 (MemStable.image rfl imageHere) 14 pc14 .x6 (q + tail) (by decide)
    intro m regs
    apply scalar_14 m q tail
    · rw [regs]
      simp (disch := decide) only [prepared, t14, t13, t12, t11, writeAdvanced, finishAt, read_put_other, read_put]
    · rw [regs]
      simp (disch := decide) only [prepared, t14, writeAdvanced, finishAt, read_put_other, read_put]
  have stable15 : Stable p s t15 := stable_write stable14 _ _ _ _ rfl
  have pc15 : t15.regs.get? .PC = some (sitePC base 15) := by
    rw [← next_pc base 14 15 (by decide)]
    exact read_put _ _ _
  have result : t15.regs.get? .x6 = some (q + tail) := by
    simp (disch := decide) only [t15, writeAdvanced, finishAt, read_put_other, read_put]
  obtain ⟨final, run15, stableFinal, status, memory⟩ :=
    finish b imageHere stable15 pc15 rfl out link (q + tail) result
  have mem : final.mem = (patchWord s (p.physical output) (roundedWord ms)).mem :=
    memory.trans (congrArg (fun v => (patchWord s (p.physical output) v).mem) (round_by_less ms))
  refine ⟨final, ?_, stableFinal, status, mem⟩
  · have run14 := step14.cons run15
    have run13 := step13.cons run14
    have run12 := step12.cons run13
    have run11 := step11.cons run12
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

end Libp2p.BackoffSecs.RISCV64
