import Proofs.KeepOutboundARM64Frame
import Proofs.CopyARM64Steps

namespace Libp2p.KeepOutbound.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)

set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

private abbrev x2 : Reg := .gpr 2
private abbrev x19 : Reg := .gpr 19
private abbrev x20 : Reg := .gpr 20
private abbrev x21 : Reg := .gpr 21
private abbrev x22 : Reg := .gpr 22
private abbrev x23 : Reg := .gpr 23
private abbrev x25 : Reg := .gpr 25
private abbrev x26 : Reg := .gpr 26

def keptWord (s : State) : Address := s.mem.read64 (s.readReg64 .x1)
def countWord (s : State) : Address := s.mem.read64 (s.readReg64 .x1 + 8)
def quotaWord (s : State) : Address := s.mem.read64 (s.readReg64 .x1 + 16)

def move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

theorem move_effect (base : Address) (s : State) (dst src : Reg) :
    (program base).evalInst (move dst src) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  simp [move, Program.evalInst, execInstWithSvc, execLogicalShift, State.readReg,
    shiftVal, shift64, evalLogical, State.readReg64, State.writeReg, BitVec.zero_or]

def compare (left right : Reg) : Instr := .addSubShift .W64 .SUBS .xzr left right .LSL 0

theorem compare_effect (base : Address) (s : State) (left right : Reg) :
    (program base).evalInst (compare left right) s =
      (s.setPState (compareFlags (s.readReg64 left) (s.readReg64 right))).advancePC := by
  simp [compare, compareFlags, Program.evalInst, execInstWithSvc, execAddSubShift,
    evalAddSub, State.readReg, State.writeReg64, State.writeReg, shiftVal, shift64]

def initEvents (base limits : Address) : List Access :=
  [(atSite base 7,none),(atSite base 8,none),
   (atSite base 9,some ⟨limits + 0,16,false⟩),(atSite base 10,some ⟨limits + 16,8,false⟩),
   (atSite base 11,none),(atSite base 12,none),(atSite base 13,none),(atSite base 14,none)]

theorem runInitialization {base : Address} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = atSite base 7)
    (keptReadable : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (countReadable : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true)
    (quotaReadable : s.mem.canRead (s.readReg64 .x1 + 16) 8 = true) :
    ∃ t, Run base (initEvents base (s.readReg64 .x1)) s t ∧
      t.pc = atSite base 15 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 x19 = s.readReg64 .x0 ∧
      (t.readReg64 x20).toNat = min (keptWord s).toNat (countWord s).toNat ∧
      t.readReg64 x21 = countWord s ∧ t.readReg64 x22 = 0 ∧ t.readReg64 x23 = 0 ∧
      t.readReg64 x25 = quotaWord s ∧ t.readReg64 x26 = s.readReg64 x2 ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  let a7 := (s.writeReg64 x19 (s.readReg64 .x0)).advancePC
  have h7 : Step base 7 s a7 := by
    unfold a7
    rw [← move_effect base s x19 .x0]
    exact stepAt loaded running ⟨7, by decide⟩ pc (by decide +kernel) trivial
  have p7 : a7.pc = atSite base 8 := by
    change s.pc + 4 = _
    rw [pc]
    exact nextPC base 7
  let a8 := (a7.writeReg64 x26 (s.readReg64 x2)).advancePC
  have h8 : Step base 8 a7 a8 := by
    have retire := stepAt (s := a7) loaded running ⟨8, by decide⟩ p7
      (inst := move x26 x2) (by decide +kernel) trivial
    rw [move_effect] at retire
    exact retire
  have p8 : a8.pc = atSite base 9 := by
    change a7.pc + 4 = _
    rw [p7]
    exact nextPC base 8
  let a9 := ((a8.writeReg64 x20 (keptWord s)).writeReg64 x21 (countWord s)).advancePC
  have h9 : Step base 9 a8 a9 (some ⟨s.readReg64 .x1 + 0,16,false⟩) := by
    let ins := Instr.ldp .W64 false x20 x21 (.Offset .x1 0)
    have allowed : granted a8 ins := by
      change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true ∧
        s.mem.canRead (s.readReg64 .x1 + 0#64 + 8) 8 = true
      simpa only [BitVec.add_zero] using And.intro keptReadable countReadable
    have retire := stepAt (s := a8) loaded running ⟨9, by decide⟩ p8 (inst := ins) (by decide +kernel) allowed
    have effect : (program base).evalInst ins a8 = a9 := by
      have first : a8.mem.canRead (a8.readReg64 .x1) 8 = true := keptReadable
      have second : a8.mem.canRead (a8.readReg64 .x1 + 8#64) 8 = true := countReadable
      have pair : (program base).evalInst ins a8 =
          ((a8.writeReg64 x20 (a8.mem.read64 (a8.readReg64 .x1))).writeReg64 x21
            (a8.mem.read64 (a8.readReg64 .x1 + 8#64))).advancePC := by
        simp [ins, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, first, second, Memory.readSized, State.writeReg]
      exact pair
    rw [effect] at retire
    exact retire
  have p9 : a9.pc = atSite base 10 := by
    change a8.pc + 4 = _
    rw [p8]
    exact nextPC base 9
  let a10 := (a9.writeReg64 x25 (quotaWord s)).advancePC
  have h10 : Step base 10 a9 a10 (some ⟨s.readReg64 .x1 + 16,8,false⟩) := by
    let ins := Instr.ldr .W64 .X64 false x25 (.Offset .x1 16)
    have allowed : granted a9 ins := quotaReadable
    have retire := stepAt (s := a9) loaded running ⟨10, by decide⟩ p9 (inst := ins) (by decide +kernel) allowed
    have effect : (program base).evalInst ins a9 = a10 := by
      have readable : a9.mem.canRead (a9.readReg64 .x1 + 16#64) 8 = true := quotaReadable
      have load : (program base).evalInst ins a9 =
          (a9.writeReg64 x25 (a9.mem.read64 (a9.readReg64 .x1 + 16#64))).advancePC := by
        simp [ins, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, readable, Memory.readSized, State.writeReg]
      exact load
    rw [effect] at retire
    exact retire
  have p10 : a10.pc = atSite base 11 := by
    change a9.pc + 4 = _
    rw [p9]
    exact nextPC base 10
  let a11 := (a10.setPState (compareFlags (keptWord s) (countWord s))).advancePC
  have h11 : Step base 11 a10 a11 := by
    have retire := stepAt (s := a10) loaded running ⟨11, by decide⟩ p10
      (inst := compare x20 x21) (by decide +kernel) trivial
    rw [compare_effect] at retire
    exact retire
  have p11 : a11.pc = atSite base 12 := by
    change a10.pc + 4 = _
    rw [p10]
    exact nextPC base 11
  let minimum := if (keptWord s).toNat < (countWord s).toNat then keptWord s else countWord s
  let a12 := (a11.writeReg64 x20 minimum).advancePC
  have h12 : Step base 12 a11 a12 := by
    let ins := Instr.condSelect .W64 .CSEL x20 x20 x21 .CC
    have retire := stepAt (s := a11) loaded running ⟨12, by decide⟩ p11 (inst := ins) (by decide +kernel) trivial
    have effect : (program base).evalInst ins a11 = a12 := by
      have carry : a11.pstate.c = decide ((countWord s).toNat ≤ (keptWord s).toNat) :=
        compare_carry _ _
      change ((a11.writeReg64 x20 (if !a11.pstate.c then keptWord s else countWord s)).advancePC) = _
      rw [carry]
      by_cases less : (keptWord s).toNat < (countWord s).toNat
      · simp [minimum, a12, less, show ¬ (countWord s).toNat ≤ (keptWord s).toNat by omega]
      · simp [minimum, a12, less, show (countWord s).toNat ≤ (keptWord s).toNat by omega]
    rw [effect] at retire
    exact retire
  have p12 : a12.pc = atSite base 13 := by
    change a11.pc + 4 = _
    rw [p11]
    exact nextPC base 12
  let a13 := (a12.writeReg64 x22 0).advancePC
  have h13 : Step base 13 a12 a13 :=
    stepAt (s := a12) loaded running ⟨13, by decide⟩ p12
      (inst := .moveWide .W64 .MOVZ x22 0 0) (by decide +kernel) trivial
  have p13 : a13.pc = atSite base 14 := by
    change a12.pc + 4 = _
    rw [p12]
    exact nextPC base 13
  let a14 := (a13.writeReg64 x23 0).advancePC
  have h14 : Step base 14 a13 a14 :=
    stepAt (s := a13) loaded running ⟨14, by decide⟩ p13
      (inst := .moveWide .W64 .MOVZ x23 0 0) (by decide +kernel) trivial
  have p14 : a14.pc = atSite base 15 := by
    change a13.pc + 4 = _
    rw [p13]
    exact nextPC base 14
  refine ⟨a14, .next h7 (.next h8 (.next h9 (.next h10 (.next h11
    (.next h12 (.next h13 (.next h14 (.done a14)))))))), p14, running,
    rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  change minimum.toNat = _
  by_cases less : (keptWord s).toNat < (countWord s).toNat
  · simp [minimum, less, Nat.min_eq_left (Nat.le_of_lt less)]
  · simp [minimum, less, Nat.min_eq_right (Nat.le_of_not_gt less)]

end Libp2p.KeepOutbound.ARM64
