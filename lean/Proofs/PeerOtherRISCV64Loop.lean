import Proofs.PeerOtherRISCV64Scan
import Proofs.PeerOther

namespace Libp2p.PeerOther.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem natWordEq {a b : Nat} (af : a < 2^64) (bf : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro same
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf]
      using congrArg BitVec.toNat same
  · rintro rfl
    rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
theorem scan_execution {p : Placement} {s : Machine}
    {base state query output stop key : Address} {extent table count exclude : Nat}
    (entry : Boundary p s base state query output stop extent table count) (excludeFits : exclude < 2^64)
    (rows : List Entry) (index : Nat) (t : Machine) (exactCount : index + rows.length = count)
    (available : TableFrom p s state table index rows)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 5))
    (regs : LoopRegisters t state (BitVec.ofNat 64 (table + index * stride)) (BitVec.ofNat 64 rows.length)
      key (BitVec.ofNat 64 exclude)) :
    ∃ next, Prefix p base stop state query output table count t (scanTrace base state key exclude (table + index * stride) rows) next ∧
      Stable p s next ∧ next.mem = s.mem ∧ next.regs.get? .PC = some (sitePC base 17) ∧
      next.regs.get? .x13 = some (BitVec.ofNat 64 (search key exclude (table + index * stride) rows).1) := by
  induction rows generalizing index t with
  | nil =>
    obtain ⟨next, path, preserved, memory, endPC, value⟩ :=
      empty_prefix entry stable same pc regs.count
    exact ⟨next, path, preserved, memory, endPC, value⟩
  | cons row rows ih =>
    let cursor := table + index * stride
    let remaining := BitVec.ofNat 64 (rows.length + 1)
    have countBound : count ≤ 65536 := entry.geometry.countFits
    have indexBound : index < count := by simp only [List.length_cons] at exactCount; omega
    have positiveRemaining : remaining ≠ 0#64 := by
      have less : rows.length + 1 < 2^64 := by simp only [List.length_cons] at exactCount; omega
      exact fun h => by have n := (natWordEq less (by decide : 0 < 2^64)).mp h; omega
    have cursorFits : cursor < 2^64 := by
      have ending := (record_bounds entry.geometry indexBound).2.2.2
      dsimp [cursor]
      omega
    have canSkip := natWordEq cursorFits excludeFits
    have ⟨visit, first, stableVisit, sameVisit, regsVisit, pcVisit⟩ :=
      nonempty_prefix entry stable same pc regs positiveRemaining
    have retry {w : Machine} {tr : List Observation}
        (toRetry : Prefix p base stop state query output table count t tr w)
        (sw : Stable p s w) (mw : w.mem = s.mem) (pw : w.regs.get? .PC = some (sitePC base 13))
        (rw : LoopRegisters w state (BitVec.ofNat 64 cursor) remaining key (BitVec.ofNat 64 exclude)) :
        ∃ next, Prefix p base stop state query output table count t (tr ++ (retryTrace base ++
          scanTrace base state key exclude (cursor + stride) rows)) next ∧
          Stable p s next ∧ next.mem = s.mem ∧ next.regs.get? .PC = some (sitePC base 17) ∧
          next.regs.get? .x13 = some
            (BitVec.ofNat 64 (search key exclude (cursor + stride) rows).1) := by
      obtain ⟨resume, stepPath, stepStable, stepMemory, stepPC, stepRegs⟩ :=
        retry_prefix entry sw mw pw rw
      have advanced : cursor + stride = table + (index + 1) * stride := by
        simp [cursor, Nat.add_mul, Nat.add_assoc]
      have cursorEq : BitVec.ofNat 64 cursor + 1680 = BitVec.ofNat 64 (table + (index + 1) * stride) := by
        calc
          _ = BitVec.ofNat 64 (cursor + stride) := (show BitVec.ofNat 64 (cursor + stride) = BitVec.ofNat 64 cursor + BitVec.ofNat 64 stride from BitVec.ofNat_add cursor stride).symm
          _ = _ := congrArg (BitVec.ofNat 64) advanced
      have remainingEq : remaining - 1 = BitVec.ofNat 64 rows.length := by
        dsimp only [remaining]
        rw [BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      rw [cursorEq, remainingEq] at stepRegs
      have exactRest : index + 1 + rows.length = count := by simp only [List.length_cons] at exactCount; omega
      obtain ⟨done, path, ending, endingMemory, endingPC, endingValue⟩ :=
        ih (index+1) resume exactRest available.2 stepStable stepMemory stepPC stepRegs
      rw [← advanced] at endingValue path
      exact ⟨done, toRetry.append (stepPath.append path), ending, endingMemory, endingPC, endingValue⟩
    by_cases ignored : cursor = exclude
    · rw [if_pos (canSkip.mpr ignored)] at pcVisit
      have result := retry first stableVisit sameVisit pcVisit regsVisit
      simpa only [search, scanTrace, cursor, if_pos ignored] using result
    · rw [if_neg (fun h => ignored (canSkip.mp h))] at pcVisit
      let i : Fin count := ⟨index, indexBound⟩
      obtain ⟨after, checked, stableAfter, sameAfter, regsAfter, pcAfter⟩ :=
        tested_prefix entry stableVisit sameVisit pcVisit i regsVisit
      have rowEq : entryAt p s state (table + i.val * stride) = row := available.1
      rw [rowEq] at pcAfter checked
      by_cases found : row.phase = 6#32 ∧ row.peer = key
      · rw [if_pos found] at pcAfter
        refine ⟨after, ?_, stableAfter, sameAfter, pcAfter, ?_⟩
        · simpa [scanTrace, cursor, ignored, found.1, found.2] using first.append checked
        · simpa only [search, if_neg ignored, if_neg (not_not_intro found.1),
            if_neg (not_not_intro found.2), cursor] using regsAfter.index
      · rw [if_neg found] at pcAfter
        have result := retry (first.append checked) stableAfter sameAfter pcAfter regsAfter
        by_cases phase : row.phase = 6#32
        · have mismatch : row.peer ≠ key := fun h => found ⟨phase, h⟩
          simpa [search, scanTrace, ignored, phase, mismatch, cursor, List.append_assoc] using result
        · simpa [search, scanTrace, ignored, phase, cursor, checkedTrace, List.append_assoc] using result

end Libp2p.PeerOther.RISCV64
