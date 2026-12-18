import Proofs.PeerIdProtoARM64Fetch

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false

theorem effect0 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true)
    (p1 : s.mem.canWrite (s.sp + 18446744073709551600#64 + 8#64) 8 = true) :
    retire d 0 s = ((s.setMem ((s.mem.write64 (s.sp + 18446744073709551600#64) (s.readReg64 .x29)).write64 (s.sp + 18446744073709551600#64 + 8#64) (s.readReg64 .lr))).writeReg64 .sp (s.sp + 18446744073709551600#64)).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect1 (d : Relocation) (s : State) :
    retire d 1 s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

def compare64 (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

@[simp] theorem cc64 (a b : BitVec 64) :
    ConditionHolds .CC (compare64 a b) = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

@[simp] theorem cs64 (a b : BitVec 64) :
    ConditionHolds .CS (compare64 a b) = decide (b.toNat ≤ a.toNat) := by
  have h := cc64 a b
  change (!(compare64 a b).c) = _ at h
  change (compare64 a b).c = _
  by_cases v : a.toNat < b.toNat
  · simp [v] at h
    simpa [Nat.not_le.mpr v] using h
  · simp [v] at h
    simpa [Nat.le_of_not_gt v] using h

@[simp] theorem eq64 (a b : BitVec 64) :
    ConditionHolds .EQ (compare64 a b) = decide (a.toNat = b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, compare64, AddWithCarry64, ← BitVec.toNat_inj]
  have aMax := a.isLt
  have bMax := b.isLt
  omega

@[simp] theorem ne64 (a b : BitVec 64) :
    ConditionHolds .NE (compare64 a b) = decide (a.toNat ≠ b.toNat) := by
  change (!ConditionHolds .EQ (compare64 a b)) = _
  rw [eq64]
  by_cases h : a.toNat = b.toNat <;> simp [h]

@[simp] theorem hi64 (a b : BitVec 64) :
    ConditionHolds .HI (compare64 a b) = decide (b.toNat < a.toNat) := by
  change (ConditionHolds .CS (compare64 a b) &&
    !ConditionHolds .EQ (compare64 a b)) = _
  rw [cs64, eq64]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem effect2 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x0 + 16) 8 = true) :
    retire d 2 s = (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 16))).advancePC := by
  simp [State.readReg64] at p0
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, Memory.readSized, State.writeReg]

theorem effect3 (d : Relocation) (s : State) :
    retire d 3 s = { s.advancePC with pstate := compare64 (s.readReg64 .x9) 42 } := by
  cases s; rfl

theorem effect4 (d : Relocation) (s : State) :
    retire d 4 s = if ConditionHolds .HI s.pstate then s.setPC (s.pc + 44) else s.advancePC := rfl

theorem effect5 (d : Relocation) (s : State) :
    retire d 5 s = (s.writeReg64 .x9 (s.readReg64 .x9 <<< 56)).advancePC := by
  simp [retire, instructions, execInstWithSvc, State.readReg, State.writeReg,
    evalBitfield, decodeBitMasks, show (BitfieldOp.UBFM == .UBFM) = true from rfl,
    show (BitfieldOp.UBFM == .SBFM) = false from rfl]

theorem effect6 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    retire d 6 s = (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x9))).advancePC := by
  simp [State.readReg64] at p0
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, Memory.writeSized]

theorem effect7 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x0 + 24#64 + 8#64) 8 = true) :
    retire d 7 s = ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 24#64))).writeReg64 .x10 (s.mem.read64 (s.readReg64 .x0 + 24#64 + 8#64))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect8 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x1 + 8#64 + 8#64) 8 = true) :
    retire d 8 s = (s.setMem ((s.mem.write64 (s.readReg64 .x1 + 8#64) (s.readReg64 .x9)).write64 (s.readReg64 .x1 + 8#64 + 8#64) (s.readReg64 .x10))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect9 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x0 + 40#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x0 + 40#64 + 8#64) 8 = true) :
    retire d 9 s = ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 40#64))).writeReg64 .x10 (s.mem.read64 (s.readReg64 .x0 + 40#64 + 8#64))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect10 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x1 + 24#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x1 + 24#64 + 8#64) 8 = true) :
    retire d 10 s = (s.setMem ((s.mem.write64 (s.readReg64 .x1 + 24#64) (s.readReg64 .x9)).write64 (s.readReg64 .x1 + 24#64 + 8#64) (s.readReg64 .x10))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect11 (d : Relocation) (s : State)
    (p0 : s.mem.canRead (s.readReg64 .x0 + 56#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x0 + 56#64 + 8#64) 8 = true) :
    retire d 11 s = ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x0 + 56#64))).writeReg64 .x10 (s.mem.read64 (s.readReg64 .x0 + 56#64 + 8#64))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect12 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x1 + 40#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x1 + 40#64 + 8#64) 8 = true) :
    retire d 12 s = (s.setMem ((s.mem.write64 (s.readReg64 .x1 + 40#64) (s.readReg64 .x9)).write64 (s.readReg64 .x1 + 40#64 + 8#64) (s.readReg64 .x10))).advancePC := by
  simp [State.readReg64] at p0 p1
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect13 (d : Relocation) (s : State) :
    retire d 13 s = (s.writeReg64 .x0 0).advancePC := by rfl

theorem effect14 (d : Relocation) (s : State) :
    retire d 14 s = s.setPC (s.pc + 20) := by rfl

theorem effect15 (d : Relocation) (s : State) :
    retire d 15 s = (s.writeReg64 .x9 tag).advancePC := by rfl

theorem effect16 (d : Relocation) (s : State)
    (p0 : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    retire d 16 s = (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x9))).advancePC := by
  simp [State.readReg64] at p0
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, p0, Memory.writeSized]

theorem effect17 (d : Relocation) (s : State) :
    retire d 17 s = (s.writeReg64 .x1 (s.readReg64 .x1 + 8)).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect18 (d : Relocation) (s : State) :
    retire d 18 s = (s.writeReg64 .lr (s.pc+4)).setPC (s.pc + MplexHeader.ARM64.branchDisplacement d) := by
  rfl

theorem effect19 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canRead (s.sp) 8 = true)
    (p1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    retire d 19 s = (((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 (s.mem.read64 (s.sp))).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect20 (d : Relocation) (s : State) :
    retire d 20 s = s.setPC (s.readReg64 .lr) := by
  rfl



end Libp2p.PeerIdProto.ARM64
