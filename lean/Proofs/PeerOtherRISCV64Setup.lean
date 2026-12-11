import Proofs.PeerOtherRISCV64Observations

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellAddress.RISCV64 (aligned_at)

private theorem read10 (s : Machine) (v : Address) (h : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v h]

private theorem read11 (s : Machine) (v : Address) (h : s.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v h]

private theorem put13 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 13) v).run s = .ok () (put s .x13 v) := rfl

private theorem put14 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 14) v).run s = .ok () (put s .x14 v) := rfl

private theorem put15 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 15) v).run s = .ok () (put s .x15 v) := rfl

private theorem put16 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 16) v).run s = .ok () (put s .x16 v) := rfl

private theorem put17 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 17) v).run s = .ok () (put s .x17 v) := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem setup_prefix {placement : Placement} {s : Machine}
    {base state query output stop : Address} {extent table count : Nat}
    (entry : Boundary placement s base state query output stop extent table count) :
    let key := mappedBytes (placement.view s) query 8
    let exclude := mappedBytes (placement.view s) (query + 8#64) 8
    ∃ t, Prefix placement base stop state query output table count s (setupTrace base state query) t ∧
      Stable placement s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (sitePC base 5) ∧ t.regs.get? .x10 = some state ∧
      t.regs.get? .x13 = some (BitVec.ofNat 64 table) ∧ t.regs.get? .x14 = some (BitVec.ofNat 64 count) ∧
      t.regs.get? .x15 = some key ∧ t.regs.get? .x16 = some exclude ∧ t.regs.get? .x17 = some 6#64 := by
  let key := mappedBytes (placement.view s) query 8
  let exclude := mappedBytes (placement.view s) (query + 8#64) 8
  let a := writeAdvanced base 0 s .x13 (BitVec.ofNat 64 table)
  let b := writeAdvanced base 1 a .x14 (BitVec.ofNat 64 count)
  let c := writeAdvanced base 2 b .x15 key
  let d := writeAdvanced base 3 c .x16 exclude
  let e := writeAdvanced base 4 d .x17 6#64
  have stableA : Stable placement s a := stable_written _ rfl (Stable.refl placement s)
  have stableB : Stable placement s b := stable_written _ rfl stableA
  have stableC : Stable placement s c := stable_written _ rfl stableB
  have stableD : Stable placement s d := stable_written _ rfl stableC
  have stableE : Stable placement s e := stable_written _ rfl stableD
  have atA : a.regs.get? .PC = some (sitePC base 1) := by
    simp [a, writeAdvanced, finishAt, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc, read_put] <;> rfl
  have atB : b.regs.get? .PC = some (sitePC base 2) := by
    simp [b, writeAdvanced, finishAt, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc, read_put] <;> rfl
  have atC : c.regs.get? .PC = some (sitePC base 3) := by
    simp [c, writeAdvanced, finishAt, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc, read_put] <;> rfl
  have atD : d.regs.get? .PC = some (sitePC base 4) := by
    simp [d, writeAdvanced, finishAt, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc, read_put] <;> rfl
  have atE : e.regs.get? .PC = some (sitePC base 5) := by
    simp [e, writeAdvanced, finishAt, sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc, read_put] <;> rfl
  have spanBase (n : Nat) (bound : n ≤ extent) : state.toNat + n < 2^64 := by
    have := entry.geometry.endFits
    omega
  have header : 2008 ≤ table := entry.geometry.headerFits
  have whole := entry.geometry.tableFits
  have align0 := aligned_at state 1296 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
    (by decide) (spanBase _ (by omega))
  have align1 := aligned_at state 1304 8 (Or.inr (Or.inr rfl)) entry.geometry.alignedState
    (by decide) (spanBase _ (by omega))
  have align3 := aligned_at query 8 8 (Or.inr (Or.inr rfl)) entry.queryAligned
    (by decide) (by have valid := entry.queryExtent; change query.toNat + 16 ≤ 2^64 at valid; omega)
  have start : s.regs.get? .PC = some (sitePC base 0) := by
    simpa [sitePC, siteAt, sites] using entry.pc
  have loadTable := field_prefix entry (Stable.refl placement s) entry.image 0 start
    (.Regidx 13) (.Regidx 10) 1296 rfl (by rfl)
    (loan := Borrowed.offset) align0 (fun u regs => read10 u _ (by
      rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ Register.nextPC)]
      exact entry.statePointer)) .x13 rfl (by decide) put13
  rw [entry.tableHeader] at loadTable
  have loadCount := field_prefix entry stableA (Stable.codeImage (show a.mem = s.mem from rfl) entry.image) 1 atA
    (.Regidx 14) (.Regidx 10) 1304 rfl (by rfl)
    (loan := Borrowed.count) align1 (fun u regs => read10 u _ (by
      rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x10 ≠ Register.nextPC)]
      exact (read_written_other base 0 s .x10 .x13 _ (by decide) (by decide) (by decide)).trans entry.statePointer))
    .x14 rfl (by decide) put14
  have countWord : mappedBytes (placement.view a) (state + 1304#64) 8 = BitVec.ofNat 64 count := entry.countHeader
  rw [countWord] at loadCount
  have loadKey := field_prefix entry stableB (Stable.codeImage (show b.mem = s.mem from rfl) entry.image) 2 atB
    (ptr := query) (.Regidx 15) (.Regidx 11) 0 rfl (by change query + 0#64 = query; exact BitVec.add_zero _) (loan := Borrowed.key) entry.queryAligned
    (fun u regs => read11 u _ (by
      rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x11 ≠ Register.nextPC)]
      exact stableB.registers .x11 rfl |>.trans entry.queryPointer)) .x15 rfl (by decide) put15
  have loadExclusion := field_prefix entry stableC (Stable.codeImage (show c.mem = s.mem from rfl) entry.image)
    3 atC (.Regidx 16) (.Regidx 11) 8 rfl (by rfl) (loan := Borrowed.excluded) align3
    (fun u regs => read11 u _ (by
      rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x11 ≠ Register.nextPC)]
      exact stableC.registers .x11 rfl |>.trans entry.queryPointer)) .x16 rfl (by decide) put16
  have loadOpen := constant_prefix entry stableD (Stable.codeImage (show d.mem = s.mem from rfl) entry.image)
    4 atD (.Regidx 17) .x17 (by decide) rfl 6 rfl put17
  have path : Prefix placement base stop state query output table count s
      [siteObservation base 0 s, siteObservation base 1 a, siteObservation base 2 b,
        siteObservation base 3 c, siteObservation base 4 d] e :=
    loadTable.append (loadCount.append (loadKey.append (loadExclusion.append loadOpen)))
  have stateA : a.regs.get? .x10 = some state :=
    (read_written_other base 0 s .x10 .x13 _ (by decide) (by decide) (by decide)).trans entry.statePointer
  have queryB := (stableB.registers .x11 rfl).trans entry.queryPointer
  have queryC := (stableC.registers .x11 rfl).trans entry.queryPointer
  have observation := path
  rw [observe0 base state s entry.statePointer, observe1 base state a stateA,
    observe2 base query b queryB, observe3 base query c queryC,
    observe_quiet base 4 d (by decide)] at observation
  refine ⟨e, observation, stableE, rfl, atE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp only [e, d, c, b, a]
    repeat first
      | rw [read_written_same _ _ _ _ _ (by decide)]
      | rw [read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact entry.statePointer | rfl

end Libp2p.PeerOther.RISCV64
