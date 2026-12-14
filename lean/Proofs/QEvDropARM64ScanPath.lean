import Proofs.QEvDropARM64Scan
import Requirements.QEvDropARM64

namespace Libp2p.QEvDrop.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)

def scanSites (records : Events) (accepted : Nat) : List Nat :=
  match records, accepted with
  | _, 0 => [6]
  | [], _ + 1 => [6, 7, 8]
  | _ :: rest, n + 1 => [6, 7, 8, 9, 10, 11, 12] ++ scanSites rest n

structure LoopAt (base : Addr) (s : State) (part : Addr) (cursor accepted : Nat)
    (records : Events) : Prop where
  image : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = site base 6
  partReg : s.readReg64 .x5 = part
  cursorReg : s.readReg64 .x3 = BitVec.ofNat 64 cursor
  countReg : s.readReg64 .x4 = BitVec.ofNat 64 (cursor + byteCount records)
  acceptedReg : s.readReg64 .x1 = BitVec.ofNat 64 accepted
  bytesFit : cursor + byteCount records ≤ capacity
  acceptedFits : accepted < 2^64
  headers : scanHeaders s.mem part cursor records

private theorem wordNonzero (value : Nat) (positive : 0 < value) (fits : value < 2^64) :
    BitVec.ofNat 64 value ≠ 0#64 := by
  intro equal
  have actual := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at actual
  omega

@[simp] private theorem read_write_gpr (s : State) (x y : BitVec 5) (value : Addr) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases equal : x = y
  · subst y
    by_cases zero : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, zero]
  · have reverse : y ≠ x := Ne.symm equal
    by_cases zero : x = 31#5 <;>
      simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, equal, reverse, zero]

@[simp] private theorem preserve_read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
@[simp] private theorem preserve_read_flags (s : State) (r : Reg) (v : PState) :
    (s.setPState v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem preserve_read_pc (s : State) (r : Reg) (p : Addr) :
    (s.setPC p).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_advance (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] private theorem pc_flags (s : State) (v : PState) : (s.setPState v).pc = s.pc := rfl
@[simp] private theorem pc_set (s : State) (p : Addr) : (s.setPC p).pc = p := rfl
@[simp] private theorem pc_gpr (s : State) (i : BitVec 5) (v : Addr) :
    (s.writeReg64 (.gpr i) v).pc = s.pc := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl
@[simp] private theorem mem_flags (s : State) (v : PState) : (s.setPState v).mem = s.mem := rfl
@[simp] private theorem mem_set (s : State) (p : Addr) : (s.setPC p).mem = s.mem := rfl
@[simp] private theorem mem_gpr (s : State) (i : BitVec 5) (v : Addr) :
    (s.writeReg64 (.gpr i) v).mem = s.mem := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem status_advance (s : State) : s.advancePC.status = s.status := rfl
@[simp] private theorem status_flags (s : State) (v : PState) : (s.setPState v).status = s.status := rfl
@[simp] private theorem status_set (s : State) (p : Addr) : (s.setPC p).status = s.status := rfl
@[simp] private theorem status_gpr (s : State) (i : BitVec 5) (v : Addr) :
    (s.writeReg64 (.gpr i) v).status = s.status := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem flags_advance (s : State) : s.advancePC.pstate = s.pstate := rfl
@[simp] private theorem pstate_set (s : State) (v : PState) : (s.setPState v).pstate = v := rfl

private theorem carry_false (cursor span : Nat) (positive : 0 < span)
    (fits : cursor + span < 2^64) :
    (compareFlags (BitVec.ofNat 64 cursor) (BitVec.ofNat 64 (cursor + span))).c = false := by
  have small : cursor < 2^64 := by omega
  rw [compare_carry]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits, show ¬ cursor + span ≤ cursor by omega]

private theorem carry_equal (word : Addr) : (compareFlags word word).c = true := by
  rw [compare_carry]
  simp

private abbrev iteration : List Nat := [6, 7, 8, 9, 10, 11, 12]

set_option linter.unusedSimpArgs false in
private theorem loop_iteration {base s part cursor accepted record rest}
    (atLoop : LoopAt base s part cursor (accepted + 1) (record :: rest)) :
    Located base s iteration ∧
      LoopAt base (roll s iteration) part (cursor + record.length) accepted rest ∧
      (roll s iteration).mem = s.mem ∧
      (roll s iteration).readReg64 .x0 = s.readReg64 .x0 ∧
      (roll s iteration).sp = s.sp := by
  have ⟨length, read, value, headers⟩ := atLoop.headers
  have limit := atLoop.bytesFit
  have acceptedFits := atLoop.acceptedFits
  have nonzero : s.readReg64 .x1 ≠ 0#64 := by
    rw [atLoop.acceptedReg]
    exact wordNonzero _ (by omega) acceptedFits
  have skip : (compareFlags (s.readReg64 .x3) (s.readReg64 .x4)).c = false := by
    rw [atLoop.cursorReg, atLoop.countReg]
    apply carry_false
    · simp [byteCount]; omega
    · unfold capacity at limit; omega
  have afterSize :
      BitVec.ofNat 64 cursor + BitVec.ofNat 64 record.length =
        BitVec.ofNat 64 (cursor + record.length) := by rw [BitVec.ofNat_add]
  have afterCount :
      BitVec.ofNat 64 (accepted + 1) - 1#64 = BitVec.ofNat 64 accepted := by
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
  have total : cursor + byteCount (record :: rest) = cursor + record.length + byteCount rest := by
    simp [byteCount, Nat.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Located, iteration, scanPermit, scanEffect, changeReg, atLoop.pc, site, atLoop.running,
      atLoop.image, nonzero, skip, cursorAddress, BitVec.add_assoc]
    simpa [atLoop.cursorReg, atLoop.partReg] using read
  · constructor
    · simpa [roll, iteration, scanEffect, changeReg, nonzero, skip] using atLoop.image
    · simpa [roll, iteration, scanEffect, changeReg, nonzero, skip] using atLoop.running
    · simp [roll, iteration, scanEffect, changeReg, nonzero, skip, atLoop.pc, site,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · simp [roll, iteration, scanEffect, changeReg, nonzero, skip,
        Reg.x1, Reg.x3, Reg.x5, Reg.x6, atLoop.partReg]
    · simp [roll, iteration, scanEffect, changeReg, nonzero, skip, Reg.x1, Reg.x3, Reg.x5, Reg.x6,
        cursorAddress]
      simpa [Reg.x3, Reg.x5, atLoop.cursorReg, atLoop.partReg, value] using afterSize
    · simpa [roll, iteration, scanEffect, changeReg, nonzero, skip, Reg.x1, Reg.x3, Reg.x4, Reg.x6,
        total] using atLoop.countReg
    · simp [roll, iteration, scanEffect, changeReg, nonzero, skip, Reg.x1, Reg.x3, Reg.x6]
      simpa [Reg.x1, atLoop.acceptedReg] using afterCount
    · simpa [total] using limit
    · omega
    · simpa [roll, iteration, scanEffect, changeReg, nonzero, skip] using headers
  · simp [roll, iteration, scanEffect, changeReg, nonzero, skip]
  · simp [roll, iteration, scanEffect, changeReg, nonzero, skip, Reg.x0, Reg.x1, Reg.x3, Reg.x6]
  · simp [roll, iteration, scanEffect, changeReg, nonzero, skip]
    rfl

set_option linter.unusedSimpArgs false in
theorem scan_execution {base s part cursor accepted records}
    (entry : LoopAt base s part cursor accepted records) :
    let path := scanSites records accepted
    let final := roll s path
    Located base s path ∧ final.pc = site base 13 ∧ final.status = .Running ∧
      final.mem = s.mem ∧ final.readReg64 .x0 = s.readReg64 .x0 ∧ final.sp = s.sp ∧
      final.readReg64 .x4 = s.readReg64 .x4 ∧
      final.readReg64 .x3 = BitVec.ofNat 64 (cursor + removed records accepted) := by
  induction records generalizing s cursor accepted with
  | nil =>
    cases accepted with
    | zero =>
      have zero : s.readReg64 .x1 = 0#64 := entry.acceptedReg
      simp [scanSites, roll, Located, scanEffect, scanPermit, zero, entry.pc,
        entry.image, entry.running, removed, byteCount, site, BitVec.add_assoc]
      constructor
      · rfl
      · exact entry.cursorReg
    | succ n =>
      have positive : s.readReg64 .x1 ≠ 0#64 := by
        rw [entry.acceptedReg]
        exact wordNonzero _ (by omega) entry.acceptedFits
      have equality : s.readReg64 .x4 = s.readReg64 .x3 := by
        rw [entry.countReg, entry.cursorReg]
        simp [byteCount]
      have carry : (compareFlags (s.readReg64 .x3) (s.readReg64 .x4)).c = true := by
        rw [equality]
        apply carry_equal
      simp [scanSites, roll, Located, scanEffect, scanPermit, positive, carry, entry.pc,
        entry.image, entry.running, removed, byteCount, site, BitVec.add_assoc]
      constructor
      · rfl
      · exact entry.cursorReg
  | cons record rest ih =>
    cases accepted with
    | zero =>
      have zero : s.readReg64 .x1 = 0#64 := entry.acceptedReg
      simp [scanSites, roll, Located, scanEffect, scanPermit, zero, entry.pc,
        entry.image, entry.running, removed, byteCount, site, BitVec.add_assoc]
      constructor
      · rfl
      · exact entry.cursorReg
    | succ n =>
      obtain ⟨first, tail, memory, state, stack⟩ := loop_iteration entry
      obtain ⟨later, position, running, memory', state', stack', count, endCursor⟩ := ih tail
      have countBefore : (roll s iteration).readReg64 .x4 = s.readReg64 .x4 := by
        rw [tail.countReg, entry.countReg]
        simp [byteCount, Nat.add_assoc]
      change Located base s (iteration ++ scanSites rest n) ∧ _
      rw [show scanSites (record :: rest) (n + 1) = iteration ++ scanSites rest n from rfl]
      simp only [roll_append]
      refine ⟨first.append later, position, running, memory'.trans memory, state'.trans state,
        stack'.trans stack, count.trans countBefore, ?_⟩
      simpa [removed, byteCount, Nat.add_assoc] using endCursor

def eventView (e : Addr × List (Addr × Nat × Bool)) : Copy.ARM64.Event :=
  (e.1, e.2.map fun (a, n, w) => ⟨a, n, w⟩)

theorem traceFrom_append (s : State) (front back : List Nat) :
    traceFrom s (front ++ back) = traceFrom s front ++ traceFrom (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, traceFrom, roll, ih]

set_option linter.unusedSimpArgs false in
theorem scan_trace {base s part cursor accepted records}
    (entry : LoopAt base s part cursor accepted records) :
    (traceFrom s (scanSites records accepted)).map eventView =
      scanTrace base part cursor records accepted := by
  induction records generalizing s cursor accepted with
  | nil =>
    cases accepted with
    | zero => simp [traceFrom, scanSites, scanTrace, eventView, scanAccess, entry.pc]
    | succ n =>
      have positive : s.readReg64 .x1 ≠ 0#64 := by
        rw [entry.acceptedReg]
        exact wordNonzero _ (by omega) entry.acceptedFits
      simp [traceFrom, scanSites, scanTrace, eventView, scanAccess, scanEffect,
        positive, entry.pc, site, BitVec.add_assoc]
  | cons record rest ih =>
    cases accepted with
    | zero => simp [traceFrom, scanSites, scanTrace, eventView, scanAccess, entry.pc]
    | succ n =>
      obtain ⟨_, tail, _⟩ := loop_iteration entry
      have positive : s.readReg64 .x1 ≠ 0#64 := by
        rw [entry.acceptedReg]
        exact wordNonzero _ (by omega) entry.acceptedFits
      have skip : (compareFlags (s.readReg64 .x3) (s.readReg64 .x4)).c = false := by
        rw [entry.cursorReg, entry.countReg]
        apply carry_false
        · have first := entry.headers.1
          simp [byteCount]; omega
        · have bound := entry.bytesFit
          unfold capacity at bound
          omega
      change (traceFrom s (iteration ++ scanSites rest n)).map eventView = _
      rw [traceFrom_append, List.map_append, ih tail]
      simp [scanTrace, traceFrom, iteration, eventView, scanAccess, scanEffect, changeReg,
        positive, skip, entry.pc, site, BitVec.add_assoc]
      simp [cursorAddress, entry.cursorReg, entry.partReg]
      rfl

end Libp2p.QEvDrop.ARM64
