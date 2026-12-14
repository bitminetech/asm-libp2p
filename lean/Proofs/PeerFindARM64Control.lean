import Proofs.PeerFindARM64Arguments

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

structure Preserved (s t : State) : Prop where
  status : t.status = s.status
  sp : t.sp = s.sp
  queryPtr : t.readReg64 query = s.readReg64 query
  length : t.readReg64 queryLength = s.readReg64 queryLength
  outputPtr : t.readReg64 savedOutput = s.readReg64 savedOutput
  statePtr : t.readReg64 state = s.readReg64 state
  fp : t.readReg64 .x29 = s.readReg64 .x29

theorem Preserved.trans {s t u : State} (a : Preserved s t) (b : Preserved t u) :
    Preserved s u :=
  ⟨b.status.trans a.status, b.sp.trans a.sp, b.queryPtr.trans a.queryPtr,
    b.length.trans a.length, b.outputPtr.trans a.outputPtr, b.statePtr.trans a.statePtr,
    b.fp.trans a.fp⟩

theorem preserved_iff (s t : State) : Preserved s t ↔
    t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 query = s.readReg64 query ∧
    t.readReg64 queryLength = s.readReg64 queryLength ∧
    t.readReg64 savedOutput = s.readReg64 savedOutput ∧ t.readReg64 state = s.readReg64 state ∧
    t.readReg64 .x29 = s.readReg64 .x29 :=
  ⟨fun h => ⟨h.status, h.sp, h.queryPtr, h.length, h.outputPtr, h.statePtr, h.fp⟩,
   fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩

def occupiedSites : List (Fin words.length) := [⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩]
def missSites : List (Fin words.length) := [⟨32, by decide⟩, ⟨33, by decide⟩, ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩]
def hitSites : List (Fin words.length) := [⟨32, by decide⟩, ⟨33, by decide⟩, ⟨34, by decide⟩, ⟨35, by decide⟩]
def emptySites : List (Fin words.length) := [⟨14, by decide⟩, ⟨39, by decide⟩]

private theorem instruction_32 : instructions[32]! = .ldr .W64 .X64 false .x0 (.Offset .sp 144) := rfl
private theorem instruction_33 : instructions[33]! = .cbz .W64 false .x0 12 := rfl
private theorem instruction_34 : instructions[34]! = .addSubShift .W64 .SUB .x0 cursor state .LSL 0 := rfl
private theorem instruction_35 : instructions[35]! = .b 20 := rfl
private theorem instruction_39 : instructions[39]! = .moveWide .W64 .MOVZ .x0 0 0 := rfl

@[simp] private theorem sp_pc (s : State) (pc : Address) : (s.setPC pc).sp = s.sp := rfl

@[simp] private theorem widened_zero (b : BitVec 32) : b.setWidth 64 = 0#64 ↔ b = 0#32 := by
  constructor
  · intro h
    have lowered := congrArg (BitVec.setWidth 32) h
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] at lowered
    simpa using lowered
  · rintro rfl
    rfl

def inspectEvents (base slot : Address) : List Event :=
  [(site base 14, []), (site base 15, [⟨slot + 4, 4, false⟩]), (site base 16, [])]

def advanceEvents (base : Address) : List Event :=
  [(site base 36, []), (site base 37, []), (site base 38, [])]

def decisionEvents (base sp : Address) : List Event :=
  [(site base 32, [⟨sp + 144, 8, false⟩]), (site base 33, [])]

def foundEvents (base : Address) : List Event := [(site base 34, []), (site base 35, [])]

def emptyEvents (base : Address) : List Event := [(site base 14, []), (site base 39, [])]

theorem occupied_path {base : Address} (s : State)
    (pc : s.pc = site base 14) (live : s.status = .Running) (image : HasImage base s.mem)
    (read : s.mem.canRead (s.readReg64 cursor + 4#64) 4 = true)
    (more : s.readReg64 remaining ≠ 0#64)
    (slot : slotOccupancy s ≠ 0#32) :
    let t := segment s occupiedSites
    Run base (inspectEvents base (s.readReg64 cursor)) s t ∧
    t.pc = site base 17 ∧ t.mem = s.mem ∧ Preserved s t ∧
    t.readReg64 cursor = s.readReg64 cursor ∧
    t.readReg64 remaining = s.readReg64 remaining := by
  change s.mem.read32 (s.readReg64 (.gpr 21#5) + 4#64) ≠ 0#32 at slot
  change s.mem.canRead (s.readReg64 (.gpr 21#5) + 4#64) 4 = true at read
  change s.readReg64 (.gpr 22#5) ≠ 0#64 at more
  suffices h : SegmentReady base s occupiedSites ∧ eventsAt s occupiedSites =
      inspectEvents base (s.readReg64 cursor) ∧
      (segment s occupiedSites).pc = site base 17 ∧ (segment s occupiedSites).mem = s.mem ∧
      Preserved s (segment s occupiedSites) ∧
      (segment s occupiedSites).readReg64 cursor = s.readReg64 cursor ∧
      (segment s occupiedSites).readReg64 remaining = s.readReg64 remaining by
    exact ⟨h.2.1 ▸ run_segment h.1, h.2.2⟩
  simp only [occupiedSites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_14, instruction_15, instruction_16]
  simp [preserved_iff, effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg, site,
    inspectEvents, advanceEvents, decisionEvents, foundEvents, emptyEvents,
    State.readReg32, Reg.x9, Reg.x29, Reg.x0, cursor, remaining, state, query, queryLength,
    savedOutput, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    slot, read, more, image, live, pc]

theorem vacant_path {base : Address} (s : State)
    (pc : s.pc = site base 14) (live : s.status = .Running) (image : HasImage base s.mem)
    (read : s.mem.canRead (s.readReg64 cursor + 4#64) 4 = true)
    (more : s.readReg64 remaining ≠ 0#64)
    (slot : slotOccupancy s = 0#32) :
    let t := segment s vacantSites
    Run base (inspectEvents base (s.readReg64 cursor) ++ advanceEvents base) s t ∧
    t.pc = site base 14 ∧ t.mem = s.mem ∧ Preserved s t ∧
    t.readReg64 cursor = s.readReg64 cursor + 184#64 ∧
    t.readReg64 remaining = s.readReg64 remaining - 1#64 := by
  change s.mem.read32 (s.readReg64 (.gpr 21#5) + 4#64) = 0#32 at slot
  change s.mem.canRead (s.readReg64 (.gpr 21#5) + 4#64) 4 = true at read
  change s.readReg64 (.gpr 22#5) ≠ 0#64 at more
  suffices h : SegmentReady base s vacantSites ∧ eventsAt s vacantSites =
      inspectEvents base (s.readReg64 cursor) ++ advanceEvents base ∧
      (segment s vacantSites).pc = site base 14 ∧ (segment s vacantSites).mem = s.mem ∧
      Preserved s (segment s vacantSites) ∧
      (segment s vacantSites).readReg64 cursor = s.readReg64 cursor + 184#64 ∧
      (segment s vacantSites).readReg64 remaining = s.readReg64 remaining - 1#64 by
    exact ⟨h.2.1 ▸ run_segment h.1, h.2.2⟩
  simp only [vacantSites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_14, instruction_15, instruction_16, instruction_36, instruction_37, instruction_38]
  simp [preserved_iff, effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg, site,
    inspectEvents, advanceEvents, decisionEvents, foundEvents, emptyEvents,
    State.readReg32, Reg.x9, Reg.x29, Reg.x0, cursor, remaining, state, query, queryLength,
    savedOutput, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    slot, read, more, image, live, pc]

theorem miss_path {base : Address} (s : State)
    (pc : s.pc = site base 32) (live : s.status = .Running) (image : HasImage base s.mem)
    (read : s.mem.canRead (s.sp + 144#64) 8 = true) (align : s.spAligned = true)
    (value : s.mem.read64 (s.sp + 144#64) = 0#64) :
    let t := segment s missSites
    Run base (decisionEvents base s.sp ++ advanceEvents base) s t ∧
    t.pc = site base 14 ∧ t.mem = s.mem ∧ Preserved s t ∧
    t.readReg64 cursor = s.readReg64 cursor + 184#64 ∧
    t.readReg64 remaining = s.readReg64 remaining - 1#64 := by
  suffices h : SegmentReady base s missSites ∧ eventsAt s missSites =
      decisionEvents base s.sp ++ advanceEvents base ∧
      (segment s missSites).pc = site base 14 ∧ (segment s missSites).mem = s.mem ∧
      Preserved s (segment s missSites) ∧
      (segment s missSites).readReg64 cursor = s.readReg64 cursor + 184#64 ∧
      (segment s missSites).readReg64 remaining = s.readReg64 remaining - 1#64 by
    exact ⟨h.2.1 ▸ run_segment h.1, h.2.2⟩
  simp only [missSites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_32, instruction_33, instruction_36, instruction_37, instruction_38]
  simp [preserved_iff, effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg, site,
    inspectEvents, advanceEvents, decisionEvents, foundEvents, emptyEvents,
    State.readReg32, Reg.x9, Reg.x29, Reg.x0, cursor, remaining, state, query, queryLength,
    savedOutput, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    value, read, align, image, live, pc]

theorem hit_path {base : Address} (s : State)
    (pc : s.pc = site base 32) (live : s.status = .Running) (image : HasImage base s.mem)
    (read : s.mem.canRead (s.sp + 144#64) 8 = true) (align : s.spAligned = true)
    (value : s.mem.read64 (s.sp + 144#64) = 1#64) :
    let t := segment s hitSites
    Run base (decisionEvents base s.sp ++ foundEvents base) s t ∧
    t.pc = site base 40 ∧ t.mem = s.mem ∧ Preserved s t ∧
    t.readReg64 .x0 = s.readReg64 cursor - s.readReg64 state := by
  suffices h : SegmentReady base s hitSites ∧ eventsAt s hitSites =
      decisionEvents base s.sp ++ foundEvents base ∧
      (segment s hitSites).pc = site base 40 ∧ (segment s hitSites).mem = s.mem ∧
      Preserved s (segment s hitSites) ∧
      (segment s hitSites).readReg64 .x0 = s.readReg64 cursor - s.readReg64 state by
    exact ⟨h.2.1 ▸ run_segment h.1, h.2.2⟩
  simp only [hitSites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_32, instruction_33, instruction_34, instruction_35]
  simp [preserved_iff, effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg, site,
    inspectEvents, advanceEvents, decisionEvents, foundEvents, emptyEvents,
    State.readReg32, Reg.x9, Reg.x29, Reg.x0, cursor, remaining, state, query, queryLength,
    savedOutput, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    value, read, align, image, live, pc]

theorem empty_path {base : Address} (s : State)
    (pc : s.pc = site base 14) (live : s.status = .Running) (image : HasImage base s.mem)
    (zero : s.readReg64 remaining = 0#64) :
    let t := segment s emptySites
    Run base (emptyEvents base) s t ∧
    t.pc = site base 40 ∧ t.mem = s.mem ∧ Preserved s t ∧
    t.readReg64 .x0 = 0#64 := by
  change s.readReg64 (.gpr 22#5) = 0#64 at zero
  suffices h : SegmentReady base s emptySites ∧ eventsAt s emptySites =
      emptyEvents base ∧
      (segment s emptySites).pc = site base 40 ∧ (segment s emptySites).mem = s.mem ∧
      Preserved s (segment s emptySites) ∧
      (segment s emptySites).readReg64 .x0 = 0#64 by
    exact ⟨h.2.1 ▸ run_segment h.1, h.2.2⟩
  simp only [emptySites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_14, instruction_39]
  simp [preserved_iff, effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg, site,
    inspectEvents, advanceEvents, decisionEvents, foundEvents, emptyEvents,
    State.readReg32, Reg.x9, Reg.x29, Reg.x0, cursor, remaining, state, query, queryLength,
    savedOutput, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    zero, image, live, pc]

#print axioms occupied_path
#print axioms vacant_path
#print axioms hit_path
#print axioms miss_path
#print axioms empty_path

end Libp2p.PeerFind.ARM64
