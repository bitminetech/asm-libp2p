import Models.QAckedARM64
import Reference.QAcked
import Proofs.VarintLengthARM64

namespace Libp2p.QAcked.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry)

variable [placement : Placement]

private abbrev flightReg : Reg := .gpr 9
private abbrev countReg : Reg := .gpr 10

def compared (base : Val) (s : State) : State :=
  (program base).evalInst (instructions[20]!) s

def selected (base : Val) (s : State) : State :=
  (program base).evalInst (instructions[21]!) (compared base s)

def subtracted (base : Val) (s : State) : State :=
  (program base).evalInst (instructions[22]!) (selected base s)

theorem compared_effect (base : Val) (s : State) :
    compared base s =
      (s.setPState (compareFlags (s.readReg64 countReg) (s.readReg64 flightReg))).advancePC := by
  change (s.setPState (compareFlags (s.readReg64 countReg)
    (s.readReg64 flightReg <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero]

theorem selected_effect (base : Val) (s : State) :
    selected base s = ((compared base s).writeReg64 countReg
      (if (s.readReg64 countReg).toNat < (s.readReg64 flightReg).toNat then
        s.readReg64 countReg else s.readReg64 flightReg)).advancePC := by
  rw [selected, compared_effect]
  change (((s.setPState (compareFlags (s.readReg64 countReg)
    (s.readReg64 flightReg))).advancePC).writeReg64 countReg
    (if !(compareFlags (s.readReg64 countReg) (s.readReg64 flightReg)).c then
      s.readReg64 countReg else s.readReg64 flightReg)).advancePC = _
  rw [compare_carry]
  by_cases less : (s.readReg64 countReg).toNat < (s.readReg64 flightReg).toNat
  · simp [less, Nat.not_le.mpr less]
  · simp [less, Nat.le_of_not_gt less]

omit placement in
private theorem sub_value (a b : Val) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + (((~~~b).setWidth 65) + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
  bv_omega

theorem subtracted_effect (base : Val) (s : State) :
    subtracted base s = ((selected base s).writeReg64 flightReg
      (remainingWord (s.readReg64 flightReg) (s.readReg64 countReg))).advancePC := by
  unfold subtracted
  change (((selected base s).writeReg64 flightReg (AddWithCarry64
    ((selected base s).readReg64 flightReg)
    (~~~((selected base s).readReg64 countReg <<< (0 : Nat))) true).1).advancePC) = _
  rw [BitVec.shiftLeft_zero, sub_value, selected_effect, compared_effect]
  have flight (s : State) (a : Val) :
      ((s.writeReg64 countReg a).advancePC).readReg64 flightReg = s.readReg64 flightReg := by
    simp [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have count (s : State) (a : Val) :
      ((s.writeReg64 countReg a).advancePC).readReg64 countReg = a := by
    simp [State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  rw [flight, count]
  congr 2
  exact subtract_clamped _ _

end Libp2p.QAcked.ARM64
