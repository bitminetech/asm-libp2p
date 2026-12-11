import Proofs.CopyARM64Call

namespace Libp2p.Copy.ARM64

open Arm64
open Libp2p.VarintLength.ARM64
  (patchState canRead_patch read64_patch write64_commute_patch write8_allPerm write8_commute)

theorem read8_patch (memory : Arm64.Memory) (address peer : Word)
    (value : BitVec 8) (away : address ≠ peer) :
    (memory.write8 peer value).read8 address = memory.read8 address := by
  simp [Memory.write8, Memory.read8, away]

private theorem canReadByte_patch (memory : Arm64.Memory) (address peer : Word)
    (value : BitVec 8) (away : address ≠ peer) :
    (memory.write8 peer value).canRead address 1 = memory.canRead address 1 := by
  simp only [Memory.canRead, write8_allPerm]
  simp [Memory.allNoLazyFree, Memory.isLazyFree, Memory.rawPerm, Memory.write8, away]

set_option linter.unusedSimpArgs false in
theorem descriptorPatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (reg : Reg) (offset : Word)
    (away : ∀ i : Fin 8, s.readReg64 .x0 + offset + BitVec.ofNat 64 i.val ≠ peer) :
    let inst := Instr.ldr .W64 .X64 false reg (.Offset .x0 offset)
    (program base).evalInst inst (patchState s peer value) =
      patchState ((program base).evalInst inst s) peer value := by
  have grant := canRead_patch s.mem (s.readReg64 .x0 + offset) peer value away
  have reading := read64_patch s.mem (s.readReg64 .x0 + offset) peer value away
  change (if !(s.mem.write8 peer value).canRead (s.readReg64 .x0 + offset) 8 then _ else _) =
    patchState (if !s.mem.canRead (s.readReg64 .x0 + offset) 8 then _ else _) peer value
  rw [grant]
  split
  · rfl
  · change ((patchState s peer value).writeReg64 reg ((s.mem.write8 peer value).read64
      (s.readReg64 .x0 + offset))).advancePC = _
    rw [reading]
    cases reg <;> rfl

theorem payloadLoadWordPatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (away : ∀ i : Fin 8, s.readReg64 .x1 + BitVec.ofNat 64 i.val ≠ peer) :
    (program base).evalInst instructions[31]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[31]! s) peer value := by
  have grant := canRead_patch s.mem (s.readReg64 .x1) peer value away
  have reading := read64_patch s.mem (s.readReg64 .x1) peer value away
  change (if !(s.mem.write8 peer value).canRead (s.readReg64 .x1) 8 then _ else _) =
    patchState (if !s.mem.canRead (s.readReg64 .x1) 8 then _ else _) peer value
  rw [grant]
  split
  · rfl
  · change (((patchState s peer value).writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg64 .x4
      ((s.mem.write8 peer value).read64 (s.readReg64 .x1))).advancePC = _
    rw [reading]
    rfl

theorem payloadLoadBytePatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (away : s.readReg64 .x1 ≠ peer) :
    (program base).evalInst instructions[36]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[36]! s) peer value := by
  have grant := canReadByte_patch s.mem (s.readReg64 .x1) peer value away
  have reading := read8_patch s.mem (s.readReg64 .x1) peer value away
  change (if !(s.mem.write8 peer value).canRead (s.readReg64 .x1) 1 then _ else _) =
    patchState (if !s.mem.canRead (s.readReg64 .x1) 1 then _ else _) peer value
  rw [grant]
  split
  · rfl
  · change (((patchState s peer value).writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg .W32 .x4
      (((s.mem.write8 peer value).read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC = _
    rw [reading]
    rfl

theorem payloadStoreWordPatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (away : ∀ i : Fin 8, peer ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (program base).evalInst instructions[32]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[32]! s) peer value := by
  have grant : (s.mem.write8 peer value).canWrite (s.readReg64 .x2) 8 =
      s.mem.canWrite (s.readReg64 .x2) 8 := by
    simp only [Memory.canWrite, write8_allPerm]
  have memory := write64_commute_patch s.mem (s.readReg64 .x2) peer (s.readReg64 .x4) value away
  change (if !(s.mem.write8 peer value).canWrite (s.readReg64 .x2) 8 then _ else _) =
    patchState (if !s.mem.canWrite (s.readReg64 .x2) 8 then _ else _) peer value
  rw [grant]
  split
  · rfl
  · change ((s.setMem ((s.mem.write8 peer value).write64 (s.readReg64 .x2)
      (s.readReg64 .x4))).writeReg64 .x2 (s.readReg64 .x2 + 8)).advancePC = _
    rw [memory]
    rfl

theorem payloadStoreBytePatch (base : Word) (s : State) (peer : Word) (value : BitVec 8)
    (away : s.readReg64 .x2 ≠ peer) :
    (program base).evalInst instructions[37]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[37]! s) peer value := by
  have grant : (s.mem.write8 peer value).canWrite (s.readReg64 .x2) 1 =
      s.mem.canWrite (s.readReg64 .x2) 1 := by
    simp only [Memory.canWrite, write8_allPerm]
  have memory := write8_commute s.mem peer (s.readReg64 .x2)
    value ((s.readReg64 .x4).truncate 8) away.symm
  change (if !(s.mem.write8 peer value).canWrite (s.readReg64 .x2) 1 then _ else _) =
    patchState (if !s.mem.canWrite (s.readReg64 .x2) 1 then _ else _) peer value
  rw [grant]
  split
  · rfl
  · change ((s.setMem ((s.mem.write8 peer value).write8 (s.readReg64 .x2)
      ((s.readReg64 .x4).truncate 8))).writeReg64 .x2 (s.readReg64 .x2 + 1)).advancePC = _
    rw [memory]
    rfl

def DataApart (s : State) (i : Site) (peer : Word) : Prop :=
  ∀ access ∈ accessAt s i, disjoint peer access

theorem dataAddrStable (s : State) (i : Site) (peer : Word) (value : BitVec 8) :
    accessAt (patchState s peer value) i = accessAt s i := by
  unfold accessAt
  split <;> rfl

private theorem apartSingle {s : State} {i : Site} {peer address : Word} {count : Nat} {writes : Bool}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, count, writes⟩]) :
    ∀ j < count, peer ≠ address + BitVec.ofNat 64 j := by
  apply apart ⟨address, count, writes⟩
  rw [access]
  exact List.mem_cons_self

private theorem apartReadWord {s : State} {i : Site} {peer address : Word}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, 8, false⟩]) :
    ∀ j : Fin 8, address + BitVec.ofNat 64 j.val ≠ peer :=
  fun j => Ne.symm (apartSingle apart access j.val j.isLt)

private theorem apartByte {s : State} {i : Site} {peer address : Word} {writes : Bool}
    (apart : DataApart s i peer) (access : accessAt s i = [⟨address, 1, writes⟩]) :
    address ≠ peer := by
  simpa using Ne.symm (apartSingle apart access 0 (by decide))

private theorem conditionalPatch (base : Word) (s : State) (peer : Word)
    (value : BitVec 8) (cond : CondCode) (offset : Word) :
    (program base).evalInst (.bCond cond offset) (patchState s peer value) =
      patchState ((program base).evalInst (.bCond cond offset) s) peer value := by
  change (if ConditionHolds cond s.pstate then _ else _) =
    patchState (if ConditionHolds cond s.pstate then _ else _) peer value
  split <;> rfl

private theorem zeroBranchPatch (base : Word) (s : State) (peer : Word)
    (value : BitVec 8) (negate : Bool) (reg : Reg) (offset : Word) :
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

private theorem jumpPatch (base : Word) (s : State) (peer : Word)
    (value : BitVec 8) (offset : Word) :
    (program base).evalInst (.b offset) (patchState s peer value) =
      patchState ((program base).evalInst (.b offset) s) peer value := by
  change (patchState s peer value).setPC (s.pc + offset) =
    patchState (s.setPC (s.pc + offset)) peer value
  rfl

private theorem accessByIndex (s : State) (i : Site) :
    accessAt s i = match instructions[i.val]! with
      | .ldr _ size _ _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, false⟩]
      | .ldr _ size _ _ (.PostIndex reg _) => [⟨s.readReg64 reg, size.bytes, false⟩]
      | .str size _ (.PostIndex reg _) => [⟨s.readReg64 reg, size.bytes, true⟩]
      | _ => [] := by
  rw [getElem!_pos instructions i.val i.isLt]
  rfl

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 2048 in
theorem evalPatch (base : Word) (s : State) (i : Site) (peer : Word) (value : BitVec 8)
    (apart : DataApart s i peer) :
    (program base).evalInst instructions[i.val]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[i.val]! s) peer value := by
  have members : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨
      i.val = 18 ∨ i.val = 19 ∨ i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨
      i.val = 24 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨
      i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨ i.val = 35 ∨
      i.val = 36 ∨ i.val = 37 ∨ i.val = 38 ∨ i.val = 39 ∨ i.val = 40 ∨ i.val = 41 ∨
      i.val = 42 ∨ i.val = 43 ∨ i.val = 44 ∨ i.val = 45 := by omega
  rcases members with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    first
    | have h : i.val = 0 := eq
      exact descriptorPatch base s peer value .x3 40 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 1 := eq
      exact descriptorPatch base s peer value .x4 32 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 2 := eq
      exact descriptorPatch base s peer value .x7 16 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 8 := eq
      exact descriptorPatch base s peer value .x5 24 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 9 := eq
      exact descriptorPatch base s peer value .x7 8 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 10 := eq
      exact descriptorPatch base s peer value .x6 0 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 21 := eq
      exact descriptorPatch base s peer value .x7 16 (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 31 := eq
      exact payloadLoadWordPatch base s peer value (apartReadWord apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 32 := eq
      exact payloadStoreWordPatch base s peer value
        (fun j => apartSingle (count := 8) (writes := true) apart (by rw [accessByIndex, h]; rfl) j.val j.isLt)
    | have h : i.val = 36 := eq
      exact payloadLoadBytePatch base s peer value (apartByte (writes := false) apart (by rw [accessByIndex, h]; rfl))
    | have h : i.val = 37 := eq
      exact payloadStoreBytePatch base s peer value (apartByte (writes := true) apart (by rw [accessByIndex, h]; rfl))
    | exact conditionalPatch base s peer value _ _
    | exact zeroBranchPatch base s peer value _ _ _
    | exact jumpPatch base s peer value _
    | rfl

end Libp2p.Copy.ARM64
