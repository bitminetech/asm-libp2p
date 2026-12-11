import Proofs.PeerConnsRISCV64Scan

namespace Libp2p.PeerConns.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem scan_execution {p : Placement} {s : Machine}
    {base state query output stop key : Address} {extent table count : Nat}
    (entry : Boundary p s base state query output stop extent table count)
    (rows : List Entry) (index : Nat) (t : Machine) (total : Address)
    (exactCount : index + rows.length = count) (available : TableFrom p s state table index rows)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (regs : LoopRegisters t state (BitVec.ofNat 64 (table + index * stride))
      (BitVec.ofNat 64 rows.length) key total) :
    ∃ next, Prefix p base stop state query output table count t
      (scanTrace base state key (table + index * stride) rows) next ∧
      Stable p s next ∧ next.mem = s.mem ∧ next.regs.get? .PC = some (sitePC base 15) ∧
      next.regs.get? .x16 = some (total + BitVec.ofNat 64 (reference key rows)) := by
  induction rows generalizing index t total with
  | nil =>
    simpa [scanTrace] using empty_prefix entry stable same pc regs.count regs.totalReg
  | cons row rows ih =>
    let cursor := table + index * stride
    let remaining := BitVec.ofNat 64 (rows.length + 1)
    have countBound : count ≤ 65536 := entry.geometry.countFits
    have indexBound : index < count := by simp only [List.length_cons] at exactCount; omega
    have positiveRemaining : remaining ≠ 0#64 := by
      have less : rows.length + 1 < 2^64 := by simp only [List.length_cons] at exactCount; omega
      intro h
      have value := congrArg BitVec.toNat h
      simp only [remaining, BitVec.toNat_ofNat, Nat.mod_eq_of_lt less] at value
      omega
    obtain ⟨visit, first, stableVisit, sameVisit, regsVisit, pcVisit⟩ :=
      nonempty_prefix entry stable same pc regs positiveRemaining
    let i : Fin count := ⟨index, indexBound⟩
    obtain ⟨after, checked, stableAfter, sameAfter, regsAfter, pcAfter⟩ :=
      tested_prefix entry stableVisit sameVisit pcVisit i regsVisit
    have rowEq : entryAt p s state (table + i.val * stride) = row := available.1
    rw [rowEq] at regsAfter checked
    obtain ⟨resume, retry, stepStable, stepMemory, stepPC, stepRegs⟩ :=
      retry_prefix entry stableAfter sameAfter pcAfter regsAfter
    have advanced : cursor + stride = table + (index + 1) * stride := by
      simp [cursor, Nat.add_mul, Nat.add_assoc]
    have cursorEq : BitVec.ofNat 64 cursor + 1680 = BitVec.ofNat 64 (table + (index + 1) * stride) := by
      rw [← advanced]
      exact (BitVec.ofNat_add cursor stride).symm
    have remainingEq : remaining - 1 = BitVec.ofNat 64 rows.length := by
      dsimp only [remaining]
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    change LoopRegisters resume state (BitVec.ofNat 64 cursor + 1680) (remaining - 1) _ _ at stepRegs
    rw [cursorEq, remainingEq] at stepRegs
    have exactRest : index + 1 + rows.length = count := by simp only [List.length_cons] at exactCount; omega
    obtain ⟨done, path, ending, endingMemory, endingPC, endingValue⟩ :=
      ih (index + 1) resume _ exactRest available.2 stepStable stepMemory stepPC stepRegs
    rw [← advanced] at path
    refine ⟨done, first.append (checked.append (retry.append path)), ending, endingMemory, endingPC, ?_⟩
    rw [endingValue, reference_cons, BitVec.ofNat_add]
    cases qualifies key row <;> simp
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm (1#64)]

end Libp2p.PeerConns.RISCV64
