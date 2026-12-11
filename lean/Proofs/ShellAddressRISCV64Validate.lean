import Proofs.ShellAddressRISCV64Control

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellSockaddr.RISCV64 (readX5 readX6)
set_option maxHeartbeats 2500000

theorem widenCompare {w : Nat} (x y : BitVec w) (width : w ≤ 64) :
    (x.setWidth 64 == y.setWidth 64) = (x == y) := by
  by_cases h : x = y
  · simp [h]
  · have diff : x.setWidth 64 ≠ y.setWidth 64 := fun eq =>
      h (BitVec.eq_of_toNat_eq (by
        simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) width)),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by decide) width))] using congrArg BitVec.toNat eq))
    rw [(beq_eq_false_iff_ne).2 diff, (beq_eq_false_iff_ne).2 h]

abbrev Ready (p : Placement) (s : Machine) (base input output length : Address) (i : Fin 40)
    (t : Machine) : Prop :=
  Live p s t base input output length ∧ t.regs.get? .PC = some (sitePC base i)


theorem header4 {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (atEntry : Ready p s base input output length 18 t)
    (extent : (value p s input length).extent = 16) :
    let expect := (value p s input length).header != 2
    ∃ u, Prefix p s base input output length stop [18,19,20] t u ∧
      Ready p s base input output length (if expect then 38 else 21) u ∧ u.mem = t.mem := by
  intro bad
  let header := (value p s input length).header
  let t1 := writeAdvanced base 18 t .x5 (header.setWidth 64)
  let t2 := writeAdvanced base 19 t1 .x6 2
  have fit : 0 + 2 ≤ nativeExtent p s length := by
    change 2 ≤ (value p s input length).extent.toNat
    rw [extent]
    decide
  have r0 : ClosedSingle p s base input output length stop 18 t t1 := by
    simpa only [t1, header, value, BitVec.add_zero] using
      closedLoad b atEntry.1 18 atEntry.2 0 2 (.inl rfl) fit (by decide) rfl (.Regidx 5) .x5
        (by decide) rfl rfl (fun _ _ => rfl)
  have h1 := writeLive b atEntry.1 image 18 .x5 (header.setWidth 64) rfl (by decide)
  have r1 := closedImmediate b h1 19 (next_written base 18 19 t .x5 (header.setWidth 64) rfl)
    .x6 (.Regidx 6) 2 2 (by decide) rfl (fun _ => rfl)
  have h2 := writeLive b h1 image 19 .x6 2 rfl (by decide)
  have r5 : t2.regs.get? .x5 = some (header.setWidth 64) := by
    simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r6 : t2.regs.get? .x6 = some 2 := by
    simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have branch := closedBranch b h2 20 38 (next_written base 19 20 t1 .x6 2 rfl)
    58 (.Regidx 5) (.Regidx 6) false (header.setWidth 64) 2 rfl
    (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
    (fun u regs => readX5 u _ (preparedRead regs .x5 _ (by decide) r5))
    (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) r6))
  have compare : ((header.setWidth 64 == (2 : Address)) == false) = bad := by
    change ((header.setWidth 64 == (2 : BitVec 16).setWidth 64) == false) = !(header == 2)
    rw [widenCompare header (2 : BitVec 16) (by decide)]
    cases (header == 2) <;> rfl
  rw [compare] at branch
  refine ⟨selected base 20 t2 (sitePC base 38) bad,
    single_cons atEntry.1 r0 (single_cons h1 r1 (single_cons h2 branch Prefix.nil)),
    ⟨selectLive b h2 image 20 (sitePC base 38) bad, ?_⟩, ?_⟩
  · rw [selectPC]
    cases bad
    · exact congrArg some (next_pc base 20 21 rfl)
    · rfl
  · rw [selectMemory]
    rfl

theorem header6 {p : Placement} {s t : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base)
    (atEntry : Ready p s base input output length 5 t)
    (extent : (value p s input length).extent = 28) :
    let expect := (value p s input length).header != 10
    ∃ u, Prefix p s base input output length stop [5,6,7] t u ∧
      Ready p s base input output length (if expect then 38 else 8) u ∧ u.mem = t.mem := by
  intro bad
  let header := (value p s input length).header
  let t1 := writeAdvanced base 5 t .x5 (header.setWidth 64)
  let t2 := writeAdvanced base 6 t1 .x6 10
  have fit : 0 + 2 ≤ nativeExtent p s length := by
    change 2 ≤ (value p s input length).extent.toNat
    rw [extent]
    decide
  have r0 : ClosedSingle p s base input output length stop 5 t t1 := by
    simpa only [t1, header, value, BitVec.add_zero] using
      closedLoad b atEntry.1 5 atEntry.2 0 2 (.inl rfl) fit (by decide) rfl (.Regidx 5) .x5
        (by decide) rfl rfl (fun _ _ => rfl)
  have h1 := writeLive b atEntry.1 image 5 .x5 (header.setWidth 64) rfl (by decide)
  have r1 := closedImmediate b h1 6 (next_written base 5 6 t .x5 (header.setWidth 64) rfl)
    .x6 (.Regidx 6) 10 10 (by decide) rfl (fun _ => rfl)
  have h2 := writeLive b h1 image 6 .x6 10 rfl (by decide)
  have r5 : t2.regs.get? .x5 = some (header.setWidth 64) := by
    simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r6 : t2.regs.get? .x6 = some 10 := by
    simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have branch := closedBranch b h2 7 38 (next_written base 6 7 t1 .x6 10 rfl)
    104 (.Regidx 5) (.Regidx 6) false (header.setWidth 64) 10 rfl
    (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
    (fun u regs => readX5 u _ (preparedRead regs .x5 _ (by decide) r5))
    (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) r6))
  have compare : ((header.setWidth 64 == (10 : Address)) == false) = bad := by
    change ((header.setWidth 64 == (10 : BitVec 16).setWidth 64) == false) = !(header == 10)
    rw [widenCompare header (10 : BitVec 16) (by decide)]
    cases (header == 10) <;> rfl
  rw [compare] at branch
  refine ⟨selected base 7 t2 (sitePC base 38) bad,
    single_cons atEntry.1 r0 (single_cons h1 r1 (single_cons h2 branch Prefix.nil)),
    ⟨selectLive b h2 image 7 (sitePC base 38) bad, ?_⟩, ?_⟩
  · rw [selectPC]
    cases bad
    · exact congrArg some (next_pc base 7 8 rfl)
    · rfl
  · rw [selectMemory]
    rfl


theorem extents {p : Placement} {s : Machine} {base input output length stop : Address}
    (b : Boundary p s base input output length stop) (image : ImageMapped (p.view s) base) :
    let extent := (value p s input length).extent
    let indices := if extent == 16 then [0,1,2] else [0,1,2,3,4]
    let destination := if extent == 16 then 18 else if extent == 28 then 5 else 38
    ∃ t, Prefix p s base input output length stop indices s t ∧
      Ready p s base input output length destination t ∧ t.mem = s.mem := by
  intro extent indices destination
  let t1 := writeAdvanced base 0 s .x5 (extent.setWidth 64)
  let t2 := writeAdvanced base 1 t1 .x6 16
  have h0 := Live.initial b image
  have r0 := extentLoad b image (by simpa [sitePC, siteAt, sites] using b.atEntry)
  have h1 := writeLive b h0 image 0 .x5 (extent.setWidth 64) rfl (by decide)
  have r1 := closedImmediate b h1 1 (next_written base 0 1 s .x5 (extent.setWidth 64) rfl)
    .x6 (.Regidx 6) 16 16 (by decide) rfl (fun _ => rfl)
  have h2 := writeLive b h1 image 1 .x6 16 rfl (by decide)
  have r5 : t2.regs.get? .x5 = some (extent.setWidth 64) := by
    simp (disch := decide) only [t2, t1, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have r6 : t2.regs.get? .x6 = some 16 := by
    simp (disch := decide) only [t2, writeAdvanced, finishAt, prepared, read_put_other, read_put]
  have branch := closedBranch b h2 2 18 (next_written base 1 2 t1 .x6 16 rfl)
    56 (.Regidx 5) (.Regidx 6) true (extent.setWidth 64) 16 rfl
    (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
    (fun u regs => readX5 u _ (preparedRead regs .x5 _ (by decide) r5))
    (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) r6))
  have compare : ((extent.setWidth 64 == (16 : Address)) == true) = (extent == 16) := by
    change ((extent.setWidth 64 == (16 : BitVec 32).setWidth 64) == true) = (extent == 16)
    rw [widenCompare extent (16 : BitVec 32) (by decide)]
    cases (extent == 16) <;> rfl
  rw [compare] at branch
  cases first : (extent == 16) with
  | true =>
    rw [first] at branch
    refine ⟨selected base 2 t2 (sitePC base 18) true, ?_, ?_, ?_⟩
    · simpa only [indices, first, if_true] using
        single_cons h0 r0 (single_cons h1 r1 (single_cons h2 branch Prefix.nil))
    · simpa only [destination, first, if_true] using And.intro
        (selectLive b h2 image 2 (sitePC base 18) true) (selectPC base 2 t2 (sitePC base 18) true)
    · rfl
  | false =>
    rw [first] at branch
    let t3 := selected base 2 t2 (sitePC base 18) false
    let t4 := writeAdvanced base 3 t3 .x6 28
    have h3 := selectLive b h2 image 2 (sitePC base 18) false
    have pc3 : t3.regs.get? .PC = some (sitePC base 3) :=
      (selectPC base 2 t2 (sitePC base 18) false).trans (congrArg some (next_pc base 2 3 rfl))
    have r3 := closedImmediate b h3 3 pc3 .x6 (.Regidx 6) 28 28 (by decide) rfl (fun _ => rfl)
    have h4 := writeLive b h3 image 3 .x6 28 rfl (by decide)
    have r5' : t4.regs.get? .x5 = some (extent.setWidth 64) := by
      simp (disch := decide) only [t4, t3, writeAdvanced, finishAt, prepared, read_put_other, selectReg, r5]
    have r6' : t4.regs.get? .x6 = some 28 := by
      simp (disch := decide) only [t4, writeAdvanced, finishAt, prepared, read_put_other, read_put]
    have second := closedBranch b h4 4 38 (next_written base 3 4 t3 .x6 28 rfl)
      114 (.Regidx 5) (.Regidx 6) false (extent.setWidth 64) 28 rfl
      (by change base + _ + _ = base + _; rw [BitVec.add_assoc]; rfl) (by decide)
      (fun u regs => readX5 u _ (preparedRead regs .x5 _ (by decide) r5'))
      (fun u regs => readX6 u _ (preparedRead regs .x6 _ (by decide) r6'))
    have compare28 : ((extent.setWidth 64 == (28 : Address)) == false) = !(extent == 28) := by
      change ((extent.setWidth 64 == (28 : BitVec 32).setWidth 64) == false) = !(extent == 28)
      rw [widenCompare extent (28 : BitVec 32) (by decide)]
      cases (extent == 28) <;> rfl
    rw [compare28] at second
    refine ⟨selected base 4 t4 (sitePC base 38) (!(extent == 28)), ?_, ?_, ?_⟩
    · simpa only [indices, first, Bool.false_eq_true, if_false] using single_cons h0 r0
        (single_cons h1 r1 (single_cons h2 branch (single_cons h3 r3 (single_cons h4 second Prefix.nil))))
    · refine ⟨selectLive b h4 image 4 (sitePC base 38) _, ?_⟩
      unfold destination
      rw [selectPC, first]
      cases (extent == 28)
      · rfl
      · exact congrArg some (next_pc base 4 5 rfl)
    · rw [selectMemory]
      rfl

end Libp2p.ShellAddress.RISCV64
