import Proofs.PeerFindARM64Call
import Proofs.ShellSizeARM64Steps

namespace Libp2p.PeerFind.ARM64
open Arm64

set_option linter.unusedSimpArgs false

def write (s : State) (reg : Reg) (value : Address) : State :=
  (s.writeReg64 reg value).advancePC

def updated (s : State) : Option (Reg × Address) → State
  | some (reg, value) => s.writeReg64 reg value
  | none => s

/-- The mathematical effect of each class in the reviewed wrapper. -/
def effect (s : State) (instruction : Instr) : State :=
  match instruction with
  | .stp .W64 first second mode =>
    let (address, base) := evalAddrMode s mode
    let memory := (s.mem.write64 address (s.readReg64 first)).write64
      (address + 8) (s.readReg64 second)
    (updated (s.setMem memory) base).advancePC
  | .ldp .W64 false first second mode =>
    let (address, base) := evalAddrMode s mode
    let withBase := updated s base
    ((withBase.writeReg64 first (s.mem.read64 address)).writeReg64 second
      (s.mem.read64 (address + 8))).advancePC
  | .ldr .W64 .X64 false target mode =>
    write s target (s.mem.read64 (evalAddrMode s mode).1)
  | .ldr .W32 .W32 false target mode =>
    write s target ((s.mem.read32 (evalAddrMode s mode).1).setWidth 64)
  | .str .X64 source mode =>
    (s.setMem (s.mem.write64 (evalAddrMode s mode).1 (s.readReg64 source))).advancePC
  | .logicalShift .W64 .ORR target .xzr source .LSL 0 =>
    write s target (s.readReg64 source)
  | .addSubImm .W64 .ADD target source immediate false =>
    write s target (s.readReg64 source + immediate.setWidth 64)
  | .addSubImm .W64 .SUB target source immediate false =>
    write s target (s.readReg64 source - immediate.setWidth 64)
  | .addSubShift .W64 .ADD target first second .LSL 0 =>
    write s target (s.readReg64 first + s.readReg64 second)
  | .addSubShift .W64 .SUB target first second .LSL 0 =>
    write s target (s.readReg64 first - s.readReg64 second)
  | .cbz .W64 false reg displacement =>
    if s.readReg64 reg = 0 then s.setPC (s.pc + displacement) else s.advancePC
  | .cbz .W32 false reg displacement =>
    if (s.readReg32 reg).setWidth 64 = 0 then s.setPC (s.pc + displacement) else s.advancePC
  | .moveWide .W64 .MOVZ target immediate 0 =>
    write s target (immediate.setWidth 64)
  | .bl displacement =>
    (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + displacement)
  | .b displacement => s.setPC (s.pc + displacement)
  | .ret reg => s.setPC (s.readReg64 reg)
  | _ => s

private theorem put_pair (p : Program) (s : State) (a b : Reg) (mode : AddrMode)
    (grant : granted s (.stp .W64 a b mode)) :
    p.evalInst (.stp .W64 a b mode) s = effect s (.stp .W64 a b mode) := by
  have first := grant.1 ⟨(evalAddrMode s mode).1, 8, true⟩ (by simp [accessAt])
  have second := grant.1 ⟨(evalAddrMode s mode).1 + 8, 8, true⟩ (by simp [accessAt])
  change s.mem.canWrite (evalAddrMode s mode).1 8 = true at first
  change s.mem.canWrite ((evalAddrMode s mode).1 + 8#64) 8 = true at second
  have aligned : checkAddrSPAligned s mode = true := by
    by_cases h : mode.baseReg = .sp
    · simp [checkAddrSPAligned, checkRegSPAligned, h, grant.2 h]
    · cases rg : mode.baseReg <;> simp_all [checkAddrSPAligned, checkRegSPAligned]
  simp only [Program.evalInst, execInstWithSvc, execStp, aligned, Bool.not_true, Bool.false_eq_true,
    if_false, first, second, Bool.and_self, Memory.writeSized, effect]
  cases h : (evalAddrMode s mode).2 <;> simp [updated, h]

private theorem get_pair (p : Program) (s : State) (a b : Reg) (mode : AddrMode)
    (grant : granted s (.ldp .W64 false a b mode)) :
    p.evalInst (.ldp .W64 false a b mode) s = effect s (.ldp .W64 false a b mode) := by
  have first := grant.1 ⟨(evalAddrMode s mode).1, 8, false⟩ (by simp [accessAt])
  have second := grant.1 ⟨(evalAddrMode s mode).1 + 8, 8, false⟩ (by simp [accessAt])
  change s.mem.canRead (evalAddrMode s mode).1 8 = true at first
  change s.mem.canRead ((evalAddrMode s mode).1 + 8#64) 8 = true at second
  have aligned : checkAddrSPAligned s mode = true := by
    by_cases h : mode.baseReg = .sp
    · simp [checkAddrSPAligned, checkRegSPAligned, h, grant.2 h]
    · cases rg : mode.baseReg <;> simp_all [checkAddrSPAligned, checkRegSPAligned]
  simp only [Program.evalInst, execInstWithSvc, execLdp, aligned, Bool.not_true, Bool.false_eq_true,
    if_false, first, second, Bool.and_self, Memory.readSized, effect, State.writeReg]
  cases h : (evalAddrMode s mode).2 <;> simp [updated, h]

private theorem aligned_mode (s : State) (mode : AddrMode)
    (align : mode.baseReg = .sp → s.spAligned = true) :
    checkAddrSPAligned s mode = true := by
  by_cases h : mode.baseReg = .sp
  · simp [checkAddrSPAligned, checkRegSPAligned, h, align h]
  · cases rg : mode.baseReg <;> simp_all [checkAddrSPAligned, checkRegSPAligned]

private theorem get_word (p : Program) (s : State) (reg : Reg) (mode : AddrMode)
    (grant : granted s (.ldr .W64 .X64 false reg mode))
    (noWriteback : (evalAddrMode s mode).2 = none) :
    p.evalInst (.ldr .W64 .X64 false reg mode) s = effect s (.ldr .W64 .X64 false reg mode) := by
  have read := grant.1 ⟨(evalAddrMode s mode).1, 8, false⟩ (by simp [accessAt])
  change s.mem.canRead (evalAddrMode s mode).1 8 = true at read
  simp [effect, write, Program.evalInst, execInstWithSvc, execLdr,
    aligned_mode s mode grant.2, read, noWriteback, Memory.readSized, State.writeReg]

private theorem get_occupancy (p : Program) (s : State)
    (grant : granted s (.ldr .W32 .W32 false .x9 (.Offset cursor 4))) :
    p.evalInst (.ldr .W32 .W32 false .x9 (.Offset cursor 4)) s =
      effect s (.ldr .W32 .W32 false .x9 (.Offset cursor 4)) := by
  have read := grant.1 ⟨s.readReg64 cursor + 4, 4, false⟩ (by simp [accessAt, evalAddrMode])
  change s.mem.canRead (s.readReg64 cursor + 4#64) 4 = true at read
  simp [effect, write, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, read, Memory.readSized,
    State.writeReg, State.writeReg32, State.writeReg64,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

private theorem put_word (p : Program) (s : State) (reg : Reg) (mode : AddrMode)
    (grant : granted s (.str .X64 reg mode))
    (noWriteback : (evalAddrMode s mode).2 = none) :
    p.evalInst (.str .X64 reg mode) s = effect s (.str .X64 reg mode) := by
  have store := grant.1 ⟨(evalAddrMode s mode).1, 8, true⟩ (by simp [accessAt])
  change s.mem.canWrite (evalAddrMode s mode).1 8 = true at store
  simp [effect, Program.evalInst, execInstWithSvc, execStr,
    aligned_mode s mode grant.2, store, noWriteback, Memory.writeSized]

private theorem addition (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

private theorem subtraction (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65),
    BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc,
    BitVec.add_comm]
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) a, BitVec.add_assoc]

private theorem subtractOne (a : Address) :
    (AddWithCarry64 a 18446744073709551614#64 true).1 = a - 1#64 :=
  subtraction a 1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5500000 in
theorem instruction_effect (base : Address) (i : Fin words.length) (s : State)
    (grant : granted s instructions[i.val]!) :
    (program base).evalInst instructions[i.val]! s = effect s instructions[i.val]! := by
  obtain ⟨i, bound⟩ := i
  change i < 49 at bound
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact put_pair _ _ _ _ _ grant
    | exact get_pair _ _ _ _ _ grant
    | exact get_word _ _ _ _ grant rfl
    | exact put_word _ _ _ _ grant rfl
    | exact get_occupancy _ _ grant
    | rfl
    | simp [instructions, effect, write, Program.evalInst, execInstWithSvc,
        execAddSubImm, execAddSubShift, evalAddSub, execLogicalShift,
        addition, subtraction, State.readReg, State.writeReg, evalLogical, shiftVal,
        State.readReg64, shift64, subtractOne]

end Libp2p.PeerFind.ARM64
