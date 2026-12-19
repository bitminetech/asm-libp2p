import Proofs.ShuffleARM64Invoke
import Proofs.ShuffleARM64Fetch
import Proofs.ShuffleAccess

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

open RandomBelow.ARM64 (subtract)
open VarintLength.ARM64 (compareFlags compare_carry)
theorem preserveText (b : Word) (d : Relocation) (m t : Memory)
    (code : loaded b d m) (same : CellsOnRange t m b 112) : loaded b d t := by
  intro i
  obtain ⟨a,ex,raw⟩ := code i
  have rel : CellsOnRange t m (b + word (4*i.val)) 4 := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by have hi : i.val < 28 := i.isLt; omega)
  exact ⟨a,(canExec_cells_eq _ _ _ _ rel).trans ex,
    (read32_of_cells (p := b + word (4*i.val)) (fun k => rel _ k.isLt)).trans raw⟩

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

theorem effect2 (d : Relocation) (s : State) :
    retire d 2 s = (s.writeReg64 .sp (s.sp - 32)).advancePC := by
  rw [← subtract]
  rfl

theorem effect14 (d : Relocation) (s : State) :
    retire d 14 s = (s.writeReg64 .x1 s.sp).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect15 (d : Relocation) (s : State) :
    retire d 15 s = (s.writeReg64 .lr (s.pc+4)).setPC (s.pc + MplexHeader.ARM64.branchDisplacement d) := by
  rfl

theorem effect5 (d : Relocation) (s : State) :
    retire d 5 s = (s.writeReg64 .x3 (s.readReg64 .x0 + (s.readReg64 .x3 <<< (2 : Nat)))).advancePC := by
  change (s.writeReg64 .x3 (AddWithCarry64 (s.readReg64 .x0) (s.readReg64 .x3 <<< (2 : Nat)) false).1).advancePC = _
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem effect8 (d : Relocation) (s : State) :
    retire d 8 s = (s.setPState (compareFlags (s.readReg64 .x4) 1)).advancePC := rfl

theorem effect9 (d : Relocation) (s : State) :
    retire d 9 s = if (!(s.pstate.c && !s.pstate.z)) then s.setPC (s.pc+60) else s.advancePC := rfl

theorem effect11 (d : Relocation) (s : State) :
    retire d 11 s = (s.writeReg64 .x4 (s.readReg64 .x4 - 1)).advancePC := by
  rw [← subtract];rfl

theorem effect23 (d : Relocation) (s : State) :
    retire d 23 s = s.setPC (s.pc + (-60)) := rfl

theorem effect24 (d : Relocation) (s : State) :
    retire d 24 s = (s.writeReg64 .x0 0).advancePC := rfl

theorem effect3 (d : Relocation) (s : State)
    (allow : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    retire d 3 s = (s.writeReg64 .x3 ((s.mem.read64 (s.readReg64 .x1)))).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect4 (d : Relocation) (s : State)
    (allow : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true) :
    retire d 4 s = (s.writeReg64 .x4 ((s.mem.read64 (s.readReg64 .x1 + 8#64)))).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect6 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canWrite (s.sp + 8#64) 8 = true) :
    retire d 6 s = (s.setMem (s.mem.write64 (s.sp + 8#64) ((s.readReg64 .x2)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect7 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canWrite (s.sp + 16#64) 8 = true) :
    retire d 7 s = (s.setMem (s.mem.write64 (s.sp + 16#64) ((s.readReg64 .x3)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect10 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canWrite (s.sp) 8 = true) :
    retire d 10 s = (s.setMem (s.mem.write64 (s.sp) ((s.readReg64 .x4)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect12 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canWrite (s.sp + 24#64) 8 = true) :
    retire d 12 s = (s.setMem (s.mem.write64 (s.sp + 24#64) ((s.readReg64 .x4)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect13 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead (s.sp + 8#64) 8 = true) :
    retire d 13 s = (s.writeReg64 .x0 ((s.mem.read64 (s.sp + 8#64)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect16 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead (s.sp) 8 = true) :
    retire d 16 s = (s.writeReg64 .x2 ((s.mem.read64 (s.sp)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect17 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead (s.sp + 16#64) 8 = true) :
    retire d 17 s = (s.writeReg64 .x3 ((s.mem.read64 (s.sp + 16#64)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect18 (d : Relocation) (s : State)
    (aligned : s.spAligned = true) (allow : s.mem.canRead (s.sp + 24#64) 8 = true) :
    retire d 18 s = (s.writeReg64 .x4 ((s.mem.read64 (s.sp + 24#64)))).advancePC := by

  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect19 (d : Relocation) (s : State)
    (allow : s.mem.canRead (s.readReg64 .x3 + (s.readReg64 .x2 <<< (2 : Nat))) 4 = true) :
    retire d 19 s = (s.writeReg64 .x5 ((s.mem.read32 (s.readReg64 .x3 + (s.readReg64 .x2 <<< (2 : Nat)))).setWidth 64)).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect20 (d : Relocation) (s : State)
    (allow : s.mem.canRead (s.readReg64 .x3 + (s.readReg64 .x4 <<< (2 : Nat))) 4 = true) :
    retire d 20 s = (s.writeReg64 .x6 ((s.mem.read32 (s.readReg64 .x3 + (s.readReg64 .x4 <<< (2 : Nat)))).setWidth 64)).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect21 (d : Relocation) (s : State)
    (allow : s.mem.canWrite (s.readReg64 .x3 + (s.readReg64 .x2 <<< (2 : Nat))) 4 = true) :
    retire d 21 s = (s.setMem (s.mem.write32 (s.readReg64 .x3 + (s.readReg64 .x2 <<< (2 : Nat))) ((s.readReg64 .x6).setWidth 32))).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]

theorem effect22 (d : Relocation) (s : State)
    (allow : s.mem.canWrite (s.readReg64 .x3 + (s.readReg64 .x4 <<< (2 : Nat))) 4 = true) :
    retire d 22 s = (s.setMem (s.mem.write32 (s.readReg64 .x3 + (s.readReg64 .x4 <<< (2 : Nat))) ((s.readReg64 .x5).setWidth 32))).advancePC := by
  simp [State.readReg64] at allow
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode, execLdr, execStr, extendVal,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg,  allow, Memory.readSized,
    Memory.writeSized, State.writeReg,State.readReg]
theorem effect25 (d : Relocation) (s : State) :
    retire d 25 s = (s.writeReg64 .sp (s.sp + 32)).advancePC := by
  simp [retire, instructions, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.add_comm] <;> rfl

theorem effect26 (d : Relocation) (s : State)
    (aligned : s.spAligned = true)
    (p0 : s.mem.canRead (s.sp) 8 = true)
    (p1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    retire d 26 s = (((s.writeReg64 .sp (s.sp + 16#64)).writeReg64 .x29 (s.mem.read64 (s.sp))).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [retire, instructions, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, p0, p1, Memory.readSized,
    Memory.writeSized, State.writeReg]

theorem effect27 (d : Relocation) (s : State) :
    retire d 27 s = s.setPC (s.readReg64 .lr) := by
  rfl



end Libp2p.Shuffle.ARM64
