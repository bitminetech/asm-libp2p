import Proofs.ZeroARM64Trace
import Proofs.CopyARM64Locality

namespace Libp2p.Zero.ARM64

open Arm64
open Libp2p.VarintLength.ARM64
  (patchState canRead_patch read64_patch write64_commute_patch write8_allPerm write8_commute)

open Libp2p.Copy.ARM64 (descriptorPatch disjoint)

theorem storeWordPatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (away : ∀ i : Fin 8, peer ≠ s.readReg64 .x1 + BitVec.ofNat 64 i.val) :
    (program base).evalInst instructions[13]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[13]! s) peer value := by
  have grant : (s.mem.write8 peer value).canWrite (s.readReg64 .x1) 8 =
      s.mem.canWrite (s.readReg64 .x1) 8 := by
    simp only [Memory.canWrite, write8_allPerm]
  have memory := write64_commute_patch s.mem (s.readReg64 .x1) peer 0#64 value away
  by_cases permitted : s.mem.canWrite (s.readReg64 .x1) 8 = true
  · have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x1) 8 = true := grant.trans permitted
    rw [storeWord base _ patched, storeWord base _ permitted]
    change (s.setMem ((s.mem.write8 peer value).write64 (s.readReg64 .x1) 0#64)).advancePC = _
    rw [memory]
    rfl
  · have denied : s.mem.canWrite (s.readReg64 .x1) 8 = false := by simpa using permitted
    have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x1) 8 = false := grant.trans denied
    change (program base).evalInst (.str .X64 .xzr (.Offset .x1 0)) (patchState s peer value) =
      patchState ((program base).evalInst (.str .X64 .xzr (.Offset .x1 0)) s) peer value
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, denied, patched]
    rfl

theorem storeBytePatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (away : s.readReg64 .x1 ≠ peer) :
    (program base).evalInst instructions[18]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[18]! s) peer value := by
  have grant : (s.mem.write8 peer value).canWrite (s.readReg64 .x1) 1 =
      s.mem.canWrite (s.readReg64 .x1) 1 := by
    simp only [Memory.canWrite, write8_allPerm]
  have memory := write8_commute s.mem peer (s.readReg64 .x1) value 0#8 away.symm
  by_cases permitted : s.mem.canWrite (s.readReg64 .x1) 1 = true
  · have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x1) 1 = true := grant.trans permitted
    rw [storeByte base _ patched, storeByte base _ permitted]
    change (s.setMem ((s.mem.write8 peer value).write8 (s.readReg64 .x1) 0#8)).advancePC = _
    rw [memory]
    rfl
  · have denied : s.mem.canWrite (s.readReg64 .x1) 1 = false := by simpa using permitted
    have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x1) 1 = false := grant.trans denied
    change (program base).evalInst (.str .B8 .xzr (.Offset .x1 0)) (patchState s peer value) =
      patchState ((program base).evalInst (.str .B8 .xzr (.Offset .x1 0)) s) peer value
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, denied, patched]
    rfl

def DataApart (s : State) (i : Site) (peer : Address) : Prop :=
  ∀ access ∈ accessAt s i, disjoint peer access

theorem dataAddrStable (s : State) (i : Site) (peer : Address) (value : BitVec 8) :
    accessAt (patchState s peer value) i = accessAt s i := by
  unfold accessAt
  split <;> rfl

private theorem apartSingle {s : State} {i : Site} {peer address : Address} {count : Nat} {writes : Bool}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, count, writes⟩]) :
    ∀ j < count, peer ≠ address + BitVec.ofNat 64 j := by
  apply apart ⟨address, count, writes⟩
  rw [access]
  exact List.mem_cons_self

private theorem apartReadWord {s : State} {i : Site} {peer address : Address}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, 8, false⟩]) :
    ∀ j : Fin 8, address + BitVec.ofNat 64 j.val ≠ peer :=
  fun j => Ne.symm (apartSingle apart access j.val j.isLt)

private theorem apartByte {s : State} {i : Site} {peer address : Address} {writes : Bool}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, 1, writes⟩]) :
    address ≠ peer := by
  simpa using Ne.symm (apartSingle apart access 0 (by decide))

private theorem conditionalPatch (base : Address) (s : State) (peer : Address)
    (value : BitVec 8) (cond : CondCode) (offset : Address) :
    (program base).evalInst (.bCond cond offset) (patchState s peer value) =
      patchState ((program base).evalInst (.bCond cond offset) s) peer value := by
  change (if ConditionHolds cond s.pstate then _ else _) =
    patchState (if ConditionHolds cond s.pstate then _ else _) peer value
  split <;> rfl

private theorem zeroBranchPatch (base : Address) (s : State) (peer : Address)
    (value : BitVec 8) (negate : Bool) (reg : Reg) (offset : Address) :
    (program base).evalInst (.cbz .W64 negate reg offset) (patchState s peer value) =
      patchState ((program base).evalInst (.cbz .W64 negate reg offset) s) peer value := by
  simp only [Program.evalInst, execInstWithSvc]
  have read : (patchState s peer value).readReg .W64 reg = s.readReg .W64 reg := rfl
  rw [read]
  let taken : Bool := if negate then (s.readReg .W64 reg == 0#64) != true else s.readReg .W64 reg == 0#64
  change (if taken then _ else _) = patchState (if taken then _ else _) peer value
  by_cases branch : taken = true
  · rw [if_pos branch, if_pos branch]
    rfl
  · rw [if_neg branch, if_neg branch]
    rfl

private theorem jumpPatch (base : Address) (s : State) (peer : Address)
    (value : BitVec 8) (offset : Address) :
    (program base).evalInst (.b offset) (patchState s peer value) =
      patchState ((program base).evalInst (.b offset) s) peer value := by
  change (patchState s peer value).setPC (s.pc + offset) =
    patchState (s.setPC (s.pc + offset)) peer value
  rfl

private theorem accessByIndex (s : State) (i : Site) :
    accessAt s i = match instructions[i.val]! with
      | .ldr _ size _ _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, false⟩]
       | .str size _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, true⟩]
      | _ => [] := by
  rw [getElem!_pos instructions i.val i.isLt]
  rfl

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 2048 in
theorem evalPatch (base : Address) (s : State) (i : Site) (peer : Address) (value : BitVec 8)
    (apart : DataApart s i peer) :
    (program base).evalInst instructions[i.val]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[i.val]! s) peer value := by
  have members : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
      i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨
      i.val = 25 := by omega
  rcases members with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    first
    | have h : i.val = 0 := eq
      exact descriptorPatch base s peer value .x2 0 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 1 := eq
      exact descriptorPatch base s peer value .x3 8 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 5 := eq
      exact descriptorPatch base s peer value .x4 16 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 13 := eq
      have seen : accessAt s i = [⟨s.readReg64 .x1 + 0#64, 8, true⟩] := by rw [accessByIndex, h]; rfl
      simp only [BitVec.add_zero] at seen
      exact storeWordPatch base s peer value
        (fun j => apartSingle (count := 8) (writes := true) apart seen j.val j.isLt)
    | have h : i.val = 18 := eq
      have seen : accessAt s i = [⟨s.readReg64 .x1 + 0#64, 1, true⟩] := by rw [accessByIndex, h]; rfl
      simp only [BitVec.add_zero] at seen
      exact storeBytePatch base s peer value (apartByte (writes := true) apart seen)
    | exact conditionalPatch base s peer value _ _
    | exact zeroBranchPatch base s peer value _ _ _
    | exact jumpPatch base s peer value _
    | rfl

end Libp2p.Zero.ARM64
