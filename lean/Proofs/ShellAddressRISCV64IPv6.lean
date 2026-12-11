import Proofs.ShellAddressRISCV64Fields
import Proofs.ShellSockaddrRISCV64Prepare

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (readX7 readX28)
open ShellSize.RISCV64 (execute_lui)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000

theorem lowWord (word : Address) : ((word <<< 32) >>> 32) = (word.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases lo : i < 32
  · simp [hi, lo, show 32 + i < 64 by omega]
  · simp [hi, lo, show ¬32 + i < 64 by omega]

theorem upperWord (word : Address) : (word >>> 32) = ((word >>> 32).setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases lo : i < 32
  · simp [hi, lo]
  · simp only [lo, decide_false, Bool.false_and, Bool.and_false]
    apply BitVec.getLsbD_of_ge
    omega

theorem ipv6Fields {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (ready : Ready p s base input output length 8 t)
    (extent : (value p s input length).extent = 28) :
    let v := value p s input length
    let indices := if v.low != 0 then [8,9,10,25]
      else if v.high.setWidth 32 == 0xffff0000 then [8,9,10,11,12,13,14,15,16,17,22,23,24]
      else [8,9,10,11,12,13,14,15,25]
    let address := ipv6Address v
    ∃ u, Prefix p s base input output length stop indices t u ∧
      Fields p s base input output length u address.family address.lowIP address.highIP ∧ u.mem = t.mem := by
  intro v indices address
  let x := v.low
  let y := v.high
  let a := (y <<< 32 : Address)
  let q := a >>> 32
  have fit8 : 8 + 8 ≤ nativeExtent p s length := by
    change 16 ≤ v.extent.toNat
    rw [extent]
    decide
  have fit9 : 16 + 8 ≤ nativeExtent p s length := by
    change 24 ≤ v.extent.toNat
    rw [extent]
    decide
  let t8 := t
  let h8 := ready.1
  let pc8 := ready.2
  let t9 := writeAdvanced base 8 t8 .x7 (x)
  have e8 : ClosedSingle p s base input output length stop 8 t8 t9 := by
    simpa only [t9, x, v, value, show ((8 : Nat) != 8) = false by decide, ShellSockaddr.RISCV64.unsigned_word] using
      closedLoad b h8 8 pc8 8 8 (.inr (.inr rfl)) fit8 (by decide) rfl (.Regidx 7) .x7
        (by decide) rfl rfl (fun _ _ => rfl)
  have h9 := writeLive b h8 image 8 .x7 (x) rfl (by decide)
  have pc9 := next_written base 8 9 t8 .x7 (x) rfl
  let t10 := writeAdvanced base 9 t9 .x28 (y)
  have e9 : ClosedSingle p s base input output length stop 9 t9 t10 := by
    simpa only [t10, y, v, value, show ((8 : Nat) != 8) = false by decide, ShellSockaddr.RISCV64.unsigned_word] using
      closedLoad b h9 9 pc9 16 8 (.inr (.inr rfl)) fit9 (by decide) rfl (.Regidx 28) .x28
        (by decide) rfl rfl (fun _ _ => rfl)
  have h10 := writeLive b h9 image 9 .x28 (y) rfl (by decide)
  have pc10 := next_written base 9 10 t9 .x28 (y) rfl
  have r9_7 : t9.regs.get? .x7 = some (x) := by
    simp (disch := decide) only [t9, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r10_7 : t10.regs.get? .x7 = some (x) := by
    simp (disch := decide) only [t10, writeAdvanced, finishAt, prepared, read_put_other, read_put, r9_7]
  have r10_28 : t10.regs.get? .x28 = some (y) := by
    simp (disch := decide) only [t10, writeAdvanced, finishAt, prepared, read_put_other, read_put]

  have e10 := closedBranch b h10 10 25 pc10 48 (.Regidx 7) (.Regidx 0) false x 0 rfl
    (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
    (fun u regs => readX7 u _ (preparedRead regs .x7 _ (by decide) r10_7)) (fun _ _ => rfl)
  have eq10 : ((x == 0) == false) = (x != 0) := by
    change ((x == 0) == false) = !(x == 0)
    cases (x == 0) <;> rfl
  rw [eq10] at e10
  by_cases hx : x = 0#64
  · have no : (x != 0) = false := by simp [hx]
    rw [no] at e10
    let t11 := selected base 10 t10 (sitePC base 25) false
    have h11 := selectLive b h10 image 10 (sitePC base 25) false
    have pc11 : t11.regs.get? .PC = some (sitePC base 11) :=
      (selectPC base 10 t10 (sitePC base 25) false).trans (congrArg some (next_pc base 10 11 rfl))
    have r11_7 : t11.regs.get? .x7 = some x := (selectReg base 10 t10 (sitePC base 25) false .x7 (by decide) (by decide)).trans r10_7
    have r11_28 : t11.regs.get? .x28 = some y := (selectReg base 10 t10 (sitePC base 25) false .x28 (by decide) (by decide)).trans r10_28
    let t12 := writeAdvanced base 11 t11 .x29 (a)
    have e11 : ClosedSingle p s base input output length stop 11 t11 t12 := closedShift b h11 11 pc11 true 32
      (.Regidx 28) (.Regidx 29) .x29 (y) (a) (by decide) (by decide) rfl
      (fun u regs => readX28 u _ (preparedRead regs .x28 _ (by decide) r11_28)) (fun _ => rfl)
    have h12 := writeLive b h11 image 11 .x29 (a) rfl (by decide)
    have pc12 := next_written base 11 12 t11 .x29 (a) rfl
    have r12_29 : t12.regs.get? .x29 = some (a) := by
      simp (disch := decide) only [t12, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    let t13 := writeAdvanced base 12 t12 .x29 (q)
    have e12 : ClosedSingle p s base input output length stop 12 t12 t13 := closedShift b h12 12 pc12 false 32
      (.Regidx 29) (.Regidx 29) .x29 (a) (q) (by decide) (by decide) rfl
      (fun u regs => readX29 u _ (preparedRead regs .x29 _ (by decide) r12_29)) (fun _ => rfl)
    have h13 := writeLive b h12 image 12 .x29 (q) rfl (by decide)
    have pc13 := next_written base 12 13 t12 .x29 (q) rfl
    have r13_29 : t13.regs.get? .x29 = some (q) := by
      simp (disch := decide) only [t13, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    let t14 := writeAdvanced base 13 t13 .x30 (0x0ffff000)
    have e13 : ClosedSingle p s base input output length stop 13 t13 t14 := by
      apply closed_write b h13.stable h13.image 13 pc13 .x30 _ (by decide)
      intro u _
      exact execute_lui u (.Regidx 30) 65535 _ (by rfl)
    have h14 := writeLive b h13 image 13 .x30 (0x0ffff000) rfl (by decide)
    have pc14 := next_written base 13 14 t13 .x30 (0x0ffff000) rfl
    have r14_30 : t14.regs.get? .x30 = some (0x0ffff000) := by
      simp (disch := decide) only [t14, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    have r14_29 : t14.regs.get? .x29 = some (q) := by
      simp (disch := decide) only [t14, writeAdvanced, finishAt, prepared, read_put_other, read_put, r13_29]
    let t15 := writeAdvanced base 14 t14 .x30 (0xffff0000)
    have e14 : ClosedSingle p s base input output length stop 14 t14 t15 := closedShift b h14 14 pc14 true 4
      (.Regidx 30) (.Regidx 30) .x30 (0x0ffff000) (0xffff0000) (by decide) (by decide) rfl
      (fun u regs => readX30 u _ (preparedRead regs .x30 _ (by decide) r14_30)) (fun _ => rfl)
    have h15 := writeLive b h14 image 14 .x30 (0xffff0000) rfl (by decide)
    have pc15 := next_written base 14 15 t14 .x30 (0xffff0000) rfl
    have r15_29 : t15.regs.get? .x29 = some (q) := by
      simp (disch := decide) only [t15, writeAdvanced, finishAt, prepared, read_put_other, read_put, r14_29]
    have r15_30 : t15.regs.get? .x30 = some (0xffff0000) := by
      simp (disch := decide) only [t15, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    have r12_28 : t12.regs.get? .x28 = some (y) := by
      simp (disch := decide) only [t12, writeAdvanced, finishAt, prepared, read_put_other, read_put, r11_28]
    have r12_7 : t12.regs.get? .x7 = some (x) := by
      simp (disch := decide) only [t12, writeAdvanced, finishAt, prepared, read_put_other, read_put, r11_7]
    have r13_28 : t13.regs.get? .x28 = some (y) := by
      simp (disch := decide) only [t13, writeAdvanced, finishAt, prepared, read_put_other, read_put, r12_28]
    have r13_7 : t13.regs.get? .x7 = some (x) := by
      simp (disch := decide) only [t13, writeAdvanced, finishAt, prepared, read_put_other, read_put, r12_7]
    have r14_28 : t14.regs.get? .x28 = some (y) := by
      simp (disch := decide) only [t14, writeAdvanced, finishAt, prepared, read_put_other, read_put, r13_28]
    have r14_7 : t14.regs.get? .x7 = some (x) := by
      simp (disch := decide) only [t14, writeAdvanced, finishAt, prepared, read_put_other, read_put, r13_7]
    have r15_28 : t15.regs.get? .x28 = some (y) := by
      simp (disch := decide) only [t15, writeAdvanced, finishAt, prepared, read_put_other, read_put, r14_28]
    have r15_7 : t15.regs.get? .x7 = some (x) := by
      simp (disch := decide) only [t15, writeAdvanced, finishAt, prepared, read_put_other, read_put, r14_7]

    have e15 := closedBranch b h15 15 25 pc15 30 (.Regidx 29) (.Regidx 30) false q 0xffff0000 rfl
      (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
      (fun u regs => readX29 u _ (preparedRead regs .x29 _ (by decide) r15_29))
      (fun u regs => readX30 u _ (preparedRead regs .x30 _ (by decide) r15_30))
    have eq15 : ((q == (0xffff0000 : Address)) == false) = !(y.setWidth 32 == 0xffff0000) := by
      change ((((y <<< 32) >>> 32) == (0xffff0000 : BitVec 32).setWidth 64) == false) = _
      rw [lowWord, widenCompare _ _ (by decide)]
      cases (y.setWidth 32 == 0xffff0000) <;> rfl
    rw [eq15] at e15
    by_cases hy : y.setWidth 32 = 0xffff0000#32
    · have cmp : (!(y.setWidth 32 == 0xffff0000)) = false := by simp [hy]
      rw [cmp] at e15
      let t16 := selected base 15 t15 (sitePC base 25) false
      have h16 := selectLive b h15 image 15 (sitePC base 25) false
      have pc16 : t16.regs.get? .PC = some (sitePC base 16) :=
        (selectPC base 15 t15 (sitePC base 25) false).trans (congrArg some (next_pc base 15 16 rfl))
      have r16_28 := (selectReg base 15 t15 (sitePC base 25) false .x28 (by decide) (by decide)).trans r15_28
      let t17 := writeAdvanced base 16 t16 .x7 (y >>> 32)
      have e16 : ClosedSingle p s base input output length stop 16 t16 t17 := closedShift b h16 16 pc16 false 32
        (.Regidx 28) (.Regidx 7) .x7 (y) (y >>> 32) (by decide) (by decide) rfl
        (fun u regs => readX28 u _ (preparedRead regs .x28 _ (by decide) r16_28)) (fun _ => rfl)
      have h17 := writeLive b h16 image 16 .x7 (y >>> 32) rfl (by decide)
      have pc17 := next_written base 16 17 t16 .x7 (y >>> 32) rfl
      have r17_7 : t17.regs.get? .x7 = some (y >>> 32) := by
        simp (disch := decide) only [t17, writeAdvanced, finishAt, prepared, read_put_other, read_put]

      let t22 := selected base 17 t17 (sitePC base 22) true
      have e17 := closedJump b h17 17 22 pc17 16 rfl
        (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
      have r22_7 := (selectReg base 17 t17 (sitePC base 22) true .x7 (by decide) (by decide)).trans r17_7
      obtain ⟨u, tail, fields, same⟩ := prepare4 (stop := stop) b image
        ⟨selectLive b h17 image 17 (sitePC base 22) true, selectPC base 17 t17 (sitePC base 22) true⟩ r22_7
      refine ⟨u, ?_, ?_, same⟩
      · simpa [indices, ← show x = v.low from rfl, ← show y = v.high from rfl, hx, hy] using
          single_cons h8 e8 (single_cons h9 e9 (single_cons h10 e10 (single_cons h11 e11 (single_cons h12 e12 (single_cons h13 e13 (single_cons h14 e14 (single_cons h15 e15 (single_cons h16 e16 (single_cons h17 e17 (tail))))))))))
      · rw [upperWord y] at fields
        simpa [address, ipv6Address, isMapped, ipv4Address, ← show x = v.low from rfl, ← show y = v.high from rfl, hx, hy] using fields

    · have cmp : (!(y.setWidth 32 == 0xffff0000)) = true := by simp [hy]
      rw [cmp] at e15
      have r25_7 := (selectReg base 15 t15 (sitePC base 25) true .x7 (by decide) (by decide)).trans r15_7
      have r25_28 := (selectReg base 15 t15 (sitePC base 25) true .x28 (by decide) (by decide)).trans r15_28
      obtain ⟨u, tail, fields, same⟩ := prepare6 (stop := stop) b image
        ⟨selectLive b h15 image 15 (sitePC base 25) true, selectPC base 15 t15 (sitePC base 25) true⟩ r25_7 r25_28
      refine ⟨u, ?_, ?_, same⟩
      · simpa [indices, ← show x = v.low from rfl, ← show y = v.high from rfl, hx, hy] using
          single_cons h8 e8 (single_cons h9 e9 (single_cons h10 e10 (single_cons h11 e11 (single_cons h12 e12 (single_cons h13 e13 (single_cons h14 e14 (single_cons h15 e15 (tail))))))))
      · simpa [address, ipv6Address, isMapped, ← show x = v.low from rfl, ← show y = v.high from rfl, hx, hy] using fields

  · have yes : (x != 0) = true := by simp [hx]
    rw [yes] at e10
    have r25_7 := (selectReg base 10 t10 (sitePC base 25) true .x7 (by decide) (by decide)).trans r10_7
    have r25_28 := (selectReg base 10 t10 (sitePC base 25) true .x28 (by decide) (by decide)).trans r10_28
    obtain ⟨u, tail, fields, same⟩ := prepare6 (stop := stop) b image
      ⟨selectLive b h10 image 10 (sitePC base 25) true, selectPC base 10 t10 (sitePC base 25) true⟩ r25_7 r25_28
    refine ⟨u, ?_, ?_, same⟩
    · simpa [indices, ← show x = v.low from rfl, hx] using single_cons h8 e8 (single_cons h9 e9 (single_cons h10 e10 (tail)))
    · simpa [address, ipv6Address, isMapped, ← show x = v.low from rfl, hx] using fields

end Libp2p.ShellAddress.RISCV64
