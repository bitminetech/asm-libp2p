import Proofs.RandomBelowARM64Fetch
import Proofs.RandomBelowNumber
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

theorem subtract (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem effect11 (d : Relocation) (s : State) :
    retire d 11 s = (s.writeReg64 .x6 (s.readReg64 .x2 >>> (63 : Nat))).advancePC := rfl

theorem effect12 (d : Relocation) (s : State) :
    retire d 12 s = (s.writeReg64 .x2 (s.readReg64 .x2 + s.readReg64 .x2)).advancePC := by
  change (s.writeReg64 .x2 (AddWithCarry64 (s.readReg64 .x2) (s.readReg64 .x2 <<< (0 : Nat)) false).1).advancePC = _
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem effect13 (d : Relocation) (s : State) :
    retire d 13 s = (s.writeReg64 .x4 (s.readReg64 .x4 + s.readReg64 .x4)).advancePC := by
  change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (s.readReg64 .x4 <<< (0 : Nat)) false).1).advancePC = _
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem effect14 (d : Relocation) (s : State) :
    retire d 14 s = (s.writeReg64 .x4 (s.readReg64 .x4 + s.readReg64 .x6)).advancePC := by
  change (s.writeReg64 .x4 (AddWithCarry64 (s.readReg64 .x4) (s.readReg64 .x6 <<< (0 : Nat)) false).1).advancePC = _
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem effect15 (d : Relocation) (s : State) :
    retire d 15 s = ((s.writeReg64 .x6 (s.readReg64 .x4 - s.readReg64 .x3)).setPState
        (compareFlags (s.readReg64 .x4) (s.readReg64 .x3))).advancePC := by
  change ((s.writeReg64 .x6 (AddWithCarry64 (s.readReg64 .x4)
    (~~~(s.readReg64 .x3 <<< (0 : Nat))) true).1).setPState
       (compareFlags (s.readReg64 .x4) (s.readReg64 .x3 <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero,subtract]

theorem effect16 (d : Relocation) (s : State) :
    retire d 16 s = (s.writeReg64 .x4 (if !s.pstate.c then s.readReg64 .x4 else s.readReg64 .x6)).advancePC := rfl

theorem effect17 (d : Relocation) (s : State) :
    retire d 17 s = ((s.writeReg64 .x5 (s.readReg64 .x5 - 1)).setPState
      (compareFlags (s.readReg64 .x5) 1)).advancePC := by
  rw [← subtract]; rfl

theorem effect18 (d : Relocation) (s : State) :
    retire d 18 s = if !s.pstate.z then s.setPC (s.pc + (-28)) else s.advancePC := rfl

end Libp2p.RandomBelow.ARM64
