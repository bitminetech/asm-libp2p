import Proofs.ByteEqualityARM64Schedule

namespace Libp2p.ByteEquality.ARM64

open Arm64
open Libp2p.VarintLength.ARM64
  (patchState applyStateWrites canRead_patch read64_patch write64_commute_patch write8_allPerm)
open Libp2p.Copy.ARM64 (disjoint descriptorPatch Peer Spares)

private theorem pairPatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (offset : Address)
    (a : ∀ i : Fin 8, s.readReg64 .x0 + offset + BitVec.ofNat 64 i.val ≠ peer)
    (b : ∀ i : Fin 8, s.readReg64 .x0 + offset + 8#64 + BitVec.ofNat 64 i.val ≠ peer) :
    let inst := Instr.ldp .W64 false .x4 x5 (.Offset .x0 offset)
    (program base).evalInst inst (patchState s peer value) =
      patchState ((program base).evalInst inst s) peer value := by
  have pa := canRead_patch s.mem (s.readReg64 .x0 + offset) peer value a
  have pb := canRead_patch s.mem (s.readReg64 .x0 + offset + 8#64) peer value b
  have va := read64_patch s.mem (s.readReg64 .x0 + offset) peer value a
  have vb := read64_patch s.mem (s.readReg64 .x0 + offset + 8#64) peer value b
  change _ = _
  simp only [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg]
  have addr : (patchState s peer value).readReg64 .x0 = s.readReg64 .x0 := rfl
  have mem : (patchState s peer value).mem = s.mem.write8 peer value := rfl
  simp only [Bool.false_eq_true, if_false] at *
  simp only [addr, mem, pa, pb, va, vb]
  by_cases fault : (!(s.mem.canRead (s.readReg64 .x0 + offset) 8 &&
      s.mem.canRead (s.readReg64 .x0 + offset + 8#64) 8)) = true
  · rw [if_pos fault, if_pos fault]
    rfl
  · rw [if_neg fault, if_neg fault]
    rfl

private theorem bytePatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (reg dest : Reg) (away : s.readReg64 reg ≠ peer)
    (ordinary : (reg = .x1 ∧ dest = x8) ∨ (reg = .x2 ∧ dest = x9)) :
    let inst := Instr.ldr .W32 .B8 false dest (.PostIndex reg 1)
    (program base).evalInst inst (patchState s peer value) =
      patchState ((program base).evalInst inst s) peer value := by
  have grant : (s.mem.write8 peer value).canRead (s.readReg64 reg) 1 =
      s.mem.canRead (s.readReg64 reg) 1 := by
    simp only [Memory.canRead, write8_allPerm]
    simp [Memory.allNoLazyFree, Memory.isLazyFree, Memory.rawPerm, Memory.write8, away]
  have reading : (s.mem.write8 peer value).read8 (s.readReg64 reg) = s.mem.read8 (s.readReg64 reg) := by
    simp [Memory.write8, Memory.read8, away]
  rcases ordinary with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    change (if !(s.mem.write8 peer value).canRead _ 1 then _ else _) =
      patchState (if !s.mem.canRead _ 1 then _ else _) peer value
    have left : (patchState s peer value).readReg64 .x1 = s.readReg64 .x1 := rfl
    have right : (patchState s peer value).readReg64 .x2 = s.readReg64 .x2 := rfl
    simp only [left, right, grant]
    split
    · rfl
    · first
      | change (((patchState s peer value).writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg .W32 x8
          (((s.mem.write8 peer value).read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC = _
      | change (((patchState s peer value).writeReg64 .x2 (s.readReg64 .x2 + 1)).writeReg .W32 x9
          (((s.mem.write8 peer value).read8 (s.readReg64 .x2)).zeroExtend 64)).advancePC = _
      rw [reading]
      rfl

private theorem storePatch (base : Address) (s : State) (peer : Address) (value : BitVec 8)
    (away : ∀ i : Fin 8, peer ≠ s.readReg64 .x3 + BitVec.ofNat 64 i.val) :
    (program base).evalInst instructions[27]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[27]! s) peer value := by
  have grant : (s.mem.write8 peer value).canWrite (s.readReg64 .x3) 8 =
      s.mem.canWrite (s.readReg64 .x3) 8 := by
    simp only [Memory.canWrite, write8_allPerm]
  have memory := write64_commute_patch s.mem (s.readReg64 .x3) peer (s.readReg64 x7) value away
  by_cases permitted : s.mem.canWrite (s.readReg64 .x3) 8 = true
  · have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x3) 8 = true := grant.trans permitted
    rw [storeBit base _ patched, storeBit base _ permitted]
    change (s.setMem ((s.mem.write8 peer value).write64 (s.readReg64 .x3) (s.readReg64 x7))).advancePC = _
    rw [memory]
    rfl
  · have denied : s.mem.canWrite (s.readReg64 .x3) 8 = false := by simpa using permitted
    have patched : (patchState s peer value).mem.canWrite
        ((patchState s peer value).readReg64 .x3) 8 = false := grant.trans denied
    change (program base).evalInst (.str .X64 x7 (.Offset .x3 0)) (patchState s peer value) =
      patchState ((program base).evalInst (.str .X64 x7 (.Offset .x3 0)) s) peer value
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, denied, patched]
    rfl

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
      | .ldp .W64 _ _ _ (.Offset reg offset) =>
          let address := s.readReg64 reg + offset
          [⟨address, 8, false⟩, ⟨address + 8, 8, false⟩]
      | .ldr _ size _ _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, false⟩]
      | .ldr _ size _ _ (.PostIndex reg _) => [⟨s.readReg64 reg, size.bytes, false⟩]
      | .str size _ (.Offset reg offset) => [⟨s.readReg64 reg + offset, size.bytes, true⟩]
      | _ => [] := by
  rw [getElem!_pos instructions i.val i.isLt]
  rfl

private theorem spareAccess {s : State} {i : Site} {peer address : Address} {n : Nat} {w : Bool}
    (away : ∀ a ∈ accessAt s i, disjoint peer a)
    (seen : ⟨address, n, w⟩ ∈ accessAt s i) (j : Fin n) :
    address + BitVec.ofNat 64 j.val ≠ peer :=
  Ne.symm (away _ seen j.val j.isLt)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 2048 in
theorem evalPatch : LocalStep := by
  intro base s i peer value apart
  have casesAt : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨
      i.val = 20 ∨ i.val = 21 ∨ i.val = 22 ∨ i.val = 23 ∨ i.val = 24 ∨
      i.val = 25 ∨ i.val = 26 ∨ i.val = 27 ∨ i.val = 28 ∨ i.val = 29 ∨
      i.val = 30 ∨ i.val = 31 ∨ i.val = 32 ∨ i.val = 33 ∨ i.val = 34 ∨
      i.val = 35 := by omega
  rcases casesAt with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]
  all_goals
    first
    | have h : i.val = 0 := eq
      exact pairPatch base s peer value 0 (spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_self))
        (spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
    | have h : i.val = 8 := eq
      exact pairPatch base s peer value 16 (spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_self))
        (spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_of_mem _ List.mem_cons_self))
    | have h : i.val = 4 := eq
      exact descriptorPatch base s peer value x6 32
        (spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_self))
    | have h : i.val = 19 := eq
      exact bytePatch base s peer value .x1 x8
        (by simpa using spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_self) (0 : Fin 1))
        (.inl ⟨rfl, rfl⟩)
    | have h : i.val = 20 := eq
      exact bytePatch base s peer value .x2 x9
        (by simpa using spareAccess apart (by rw [accessByIndex, h]; exact List.mem_cons_self) (0 : Fin 1))
        (.inr ⟨rfl, rfl⟩)
    | have h : i.val = 27 := eq
      have seen : (⟨s.readReg64 .x3, 8, true⟩ : DataAccess) ∈ accessAt s i := by
        rw [accessByIndex, h]
        change (⟨s.readReg64 .x3, 8, true⟩ : DataAccess) ∈ [⟨s.readReg64 .x3 + 0#64, 8, true⟩]
        rw [BitVec.add_zero]
        exact List.mem_cons_self
      exact storePatch base s peer value (fun j => Ne.symm (spareAccess apart seen j))
    | exact conditionalPatch base s peer value _ _
    | exact zeroBranchPatch base s peer value _ _ _
    | exact jumpPatch base s peer value _
    | rfl

theorem call_schedule {base : Address} {s : State} (entry : Entry base s)
    (slots : List (List Peer)) (size : slots.length = (trace base s).length + 1)
    (away : ∀ w ∈ slots.flatten, ∀ e ∈ trace base s, Spares w.1 e) :
    ∃ t, Serial base s t ∧
      Scheduled base slots (callSites (descriptor s)) (trace base s)
        s (applyStateWrites t slots.flatten) ∧ t.pc = s.readReg64 .lr ∧ t.status = s.status ∧
      t.mem = resultMemory s ∧ t.readReg64 .x0 = expectedStatus s := by
  obtain ⟨t, run, ret, live, mem, status, _⟩ := call entry
  exact ⟨t, run, Run.schedule evalPatch run slots size away, ret, live, mem, status⟩

end Libp2p.ByteEquality.ARM64
