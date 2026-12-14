import Proofs.PeerFindARM64Steps

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)

theorem run_effect {base : Address} {s : State} (index : Fin words.length)
    (pc : s.pc = site base index) (live : s.status = .Running)
    (image : HasImage base s.mem) (grant : granted s instructions[index.val]!) :
    Run base [(site base index, accessAt s instructions[index.val]!)] s
      (effect s instructions[index.val]!) := by
  rw [← instruction_effect base index s grant]
  have loaded : (program base).fetchMem s.mem s.pc = some instructions[index.val]! :=
    pc ▸ fetch image index
  have step := Run.wrapper index pc live loaded grant (.done _)
  simpa only [pc] using step

/-- The state reached by performing the reviewed effects at the specified sites. -/
def segment (s : State) : List (Fin words.length) → State
  | [] => s
  | i :: rest => segment (effect s instructions[i.val]!) rest

def eventsAt (s : State) : List (Fin words.length) → List Event
  | [] => []
  | i :: rest =>
    let instruction := instructions[i.val]!
    (s.pc, accessAt s instruction) :: eventsAt (effect s instruction) rest

/-- The checks for a segment apply to every intermediate state, including its actual PC. -/
def SegmentReady (base : Address) (s : State) : List (Fin words.length) → Prop
  | [] => True
  | i :: rest =>
    s.pc = site base i ∧ s.status = .Running ∧ HasImage base s.mem ∧
    granted s instructions[i.val]! ∧ SegmentReady base (effect s instructions[i.val]!) rest

theorem run_segment {base : Address} {s : State} {sites : List (Fin words.length)}
    (ready : SegmentReady base s sites) : Run base (eventsAt s sites) s (segment s sites) := by
  induction sites generalizing s with
  | nil => exact .done s
  | cons i rest ih =>
    obtain ⟨pc, live, image, grant, tail⟩ := ready
    have joined := (run_effect i pc live image grant).append (ih tail)
    simpa only [eventsAt, segment, pc, List.singleton_append] using joined

@[simp] private theorem read_write_gpr (s : State) (x y : BitVec 5) (value : Address) :
    (s.writeReg64 (.gpr x) value).readReg64 (.gpr y) =
      if x = y ∧ x ≠ 31#5 then value else s.readReg64 (.gpr y) := by
  by_cases eq : x = y
  · subst y
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, z]
  · have ne : y ≠ x := Ne.symm eq
    by_cases z : x = 31#5 <;> simp [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, eq, ne, z]

@[simp] private theorem read_advance (s : State) (r : Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_flags (s : State) (r : Reg) (v : PState) :
    (s.setPState v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem read_pc (s : State) (r : Reg) (v : Address) :
    (s.setPC v).readReg64 r = s.readReg64 r := rfl
@[simp] private theorem pc_advance (s : State) : s.advancePC.pc = s.pc + 4#64 := rfl
@[simp] private theorem pc_flags (s : State) (v : PState) : (s.setPState v).pc = s.pc := rfl
@[simp] private theorem pc_set (s : State) (v : Address) : (s.setPC v).pc = v := rfl
@[simp] private theorem pc_gpr (s : State) (i : BitVec 5) (v : Address) :
    (s.writeReg64 (.gpr i) v).pc = s.pc := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl
@[simp] private theorem mem_flags (s : State) (v : PState) : (s.setPState v).mem = s.mem := rfl
@[simp] private theorem mem_set (s : State) (v : Address) : (s.setPC v).mem = s.mem := rfl
@[simp] private theorem mem_gpr (s : State) (i : BitVec 5) (v : Address) :
    (s.writeReg64 (.gpr i) v).mem = s.mem := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem status_advance (s : State) : s.advancePC.status = s.status := rfl
@[simp] private theorem status_flags (s : State) (v : PState) : (s.setPState v).status = s.status := rfl
@[simp] private theorem status_set (s : State) (v : Address) : (s.setPC v).status = s.status := rfl
@[simp] private theorem status_gpr (s : State) (i : BitVec 5) (v : Address) :
    (s.writeReg64 (.gpr i) v).status = s.status := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]
@[simp] private theorem flags_advance (s : State) : s.advancePC.pstate = s.pstate := rfl
@[simp] private theorem pstate_set (s : State) (v : PState) : (s.setPState v).pstate = v := rfl


def slotOccupancy (s : State) : BitVec 32 :=
  s.mem.read32 (s.readReg64 cursor + 4#64)

def vacant (s : State) : Prop := slotOccupancy s = 0#32

@[simp] theorem instruction_14 : instructions[14]! = .cbz .W64 false remaining 100 := rfl
@[simp] theorem instruction_15 : instructions[15]! = .ldr .W32 .W32 false .x9 (.Offset cursor 4) := rfl
@[simp] theorem instruction_16 : instructions[16]! = .cbz .W32 false .x9 80 := rfl
@[simp] theorem instruction_36 : instructions[36]! = .addSubImm .W64 .ADD cursor cursor 184 false := rfl
@[simp] theorem instruction_37 : instructions[37]! = .addSubImm .W64 .SUB remaining remaining 1 false := rfl
@[simp] theorem instruction_38 : instructions[38]! = .b (-96) := rfl

def vacantSites : List (Fin words.length) :=
  [⟨14, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩,
   ⟨36, by decide⟩, ⟨37, by decide⟩, ⟨38, by decide⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem vacant_segment (s : State) (nonempty : s.readReg64 remaining ≠ 0#64)
    (empty : vacant s) :
    let t := segment s vacantSites
    t.pc = s.pc ∧ t.mem = s.mem ∧ t.status = s.status ∧
    t.readReg64 cursor = s.readReg64 cursor + 184#64 ∧
    t.readReg64 remaining = s.readReg64 remaining - 1#64 ∧
    t.readReg64 state = s.readReg64 state ∧ t.readReg64 query = s.readReg64 query ∧
    t.readReg64 queryLength = s.readReg64 queryLength ∧
    t.readReg64 savedOutput = s.readReg64 savedOutput := by
  change s.mem.read32 (s.readReg64 (.gpr 21#5) + 4#64) = 0#32 at empty
  change s.readReg64 (.gpr 22#5) ≠ 0#64 at nonempty
  simp only [vacantSites, segment, Fin.val_mk, instruction_14, instruction_15, instruction_16,
    instruction_36, instruction_37, instruction_38]
  simp [effect, write, evalAddrMode, nonempty, empty,
    State.readReg32, Reg.x9, cursor, remaining, state, query, queryLength, savedOutput,
    BitVec.add_assoc,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]


set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem vacant_ready {base : Address} {s : State}
    (pc : s.pc = site base 14) (live : s.status = .Running)
    (image : HasImage base s.mem)
    (read : s.mem.canRead (s.readReg64 cursor + 4#64) 4 = true)
    (nonempty : s.readReg64 remaining ≠ 0#64) (empty : vacant s) :
    SegmentReady base s vacantSites := by
  change s.mem.read32 (s.readReg64 (.gpr 21#5) + 4#64) = 0#32 at empty
  change s.readReg64 (.gpr 22#5) ≠ 0#64 at nonempty
  change s.mem.canRead (s.readReg64 (.gpr 21#5) + 4#64) 4 = true at read
  simp only [vacantSites, SegmentReady, Fin.val_mk, instruction_14, instruction_15, instruction_16,
    instruction_36, instruction_37, instruction_38]
  simp [effect, write, evalAddrMode, accessAt, granted, AddrMode.baseReg,
    nonempty, empty, read, live, image, pc, site,
    State.readReg32, Reg.x9, cursor, remaining, BitVec.add_assoc,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

theorem instruction_17 : instructions[17]! =
  .addSubImm .W64 .ADD .x0 cursor 24 false := rfl
theorem instruction_18 : instructions[18]! =
  .ldr .W64 .X64 false .x1 (.Offset cursor 16) := rfl
theorem instruction_19 : instructions[19]! =
  .logicalShift .W64 .ORR inputLength .xzr query .LSL 0 := rfl
theorem instruction_20 : instructions[20]! =
  .logicalShift .W64 .ORR output .xzr queryLength .LSL 0 := rfl
theorem instruction_21 : instructions[21]! =
  .moveWide .W64 .MOVZ .x5 48 0 := rfl
theorem instruction_22 : instructions[22]! =
  .moveWide .W64 .MOVZ .x4 48 0 := rfl
theorem instruction_23 : instructions[23]! =
  .str .X64 .x4 (.Offset .sp 96) := rfl
theorem instruction_24 : instructions[24]! =
  .str .X64 .xzr (.Offset .sp 104) := rfl
theorem instruction_25 : instructions[25]! =
  .stp .W64 .x5 .xzr (.Offset .sp 112) := rfl
theorem instruction_26 : instructions[26]! =
  .stp .W64 .x1 output (.Offset .sp 128) := rfl
theorem instruction_27 : instructions[27]! =
  .str .X64 .xzr (.Offset .sp 144) := rfl
theorem instruction_28 : instructions[28]! =
  .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0 := rfl
theorem instruction_29 : instructions[29]! =
  .addSubImm .W64 .ADD .x0 .sp 96 false := rfl
theorem instruction_30 : instructions[30]! =
  .addSubImm .W64 .ADD output .sp 144 false := rfl

def argumentsSites : List (Fin words.length) :=
  [⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩, ⟨20, by decide⟩,
   ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩,
   ⟨25, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩,
   ⟨29, by decide⟩, ⟨30, by decide⟩]

def argumentsMemory (s : State) : Memory :=
  let m := s.mem.write64 (s.sp + 96#64) 48#64
  let m := m.write64 (s.sp + 104#64) 0#64
  let m := m.write64 (s.sp + 112#64) 48#64
  let m := m.write64 (s.sp + 120#64) 0#64
  let m := m.write64 (s.sp + 128#64) (s.mem.read64 (s.readReg64 cursor + 16#64))
  let m := m.write64 (s.sp + 136#64) (s.readReg64 queryLength)
  m.write64 (s.sp + 144#64) 0#64

@[simp] private theorem mem_setMem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

@[simp] private theorem read_setMem (s : State) (m : Memory) (r : Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

@[simp] private theorem pc_setMem (s : State) (m : Memory) :
    (s.setMem m).pc = s.pc := rfl

@[simp] private theorem status_setMem (s : State) (m : Memory) :
    (s.setMem m).status = s.status := rfl

@[simp] private theorem sp_setMem (s : State) (m : Memory) :
    (s.setMem m).sp = s.sp := rfl

@[simp] private theorem sp_advance (s : State) : s.advancePC.sp = s.sp := rfl

@[simp] private theorem sp_gpr (s : State) (i : BitVec 5) (v : Address) :
    (s.writeReg64 (.gpr i) v).sp = s.sp := by
  by_cases zr : i = 31#5 <;> simp [State.writeReg64, zr]

@[simp] private theorem read_sp (s : State) : s.readReg64 .sp = s.sp := rfl

@[simp] private theorem read_zr (s : State) : s.readReg64 .xzr = 0#64 := rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
theorem arguments_effect (s : State) :
    let t := segment s argumentsSites
    t.pc = s.pc + 56#64 ∧ t.mem = argumentsMemory s ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x0 = s.sp + 96#64 ∧
    t.readReg64 .x1 = s.readReg64 cursor + 24#64 ∧
    t.readReg64 inputLength = s.readReg64 query ∧
    t.readReg64 output = s.sp + 144#64 ∧
    t.readReg64 cursor = s.readReg64 cursor ∧ t.readReg64 remaining = s.readReg64 remaining ∧
    t.readReg64 state = s.readReg64 state ∧ t.readReg64 query = s.readReg64 query ∧
    t.readReg64 queryLength = s.readReg64 queryLength ∧
    t.readReg64 savedOutput = s.readReg64 savedOutput := by
  simp only [argumentsSites, segment, Fin.val_mk, instruction_17, instruction_18, instruction_19,
    instruction_20, instruction_21, instruction_22, instruction_23, instruction_24, instruction_25,
    instruction_26, instruction_27, instruction_28, instruction_29, instruction_30]
  simp [effect, write, updated, evalAddrMode, argumentsMemory, cursor, remaining, state, query,
    queryLength, inputLength, output, savedOutput, Reg.x0, Reg.x1, Reg.x4, Reg.x5,
    BitVec.add_assoc]

end Libp2p.PeerFind.ARM64
