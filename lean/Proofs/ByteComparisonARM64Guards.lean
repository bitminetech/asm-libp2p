import Proofs.ByteComparisonARM64Prefix
import Proofs.ByteComparison

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x6 x7)
open VarintLength.ARM64 (compareFlags)

inductive BoundsSide where
  | left
  | right
  deriving DecidableEq

def BoundsSide.offset : BoundsSide → Address
  | .left => 0
  | .right => 16

def BoundsSide.lengthReg : BoundsSide → Reg
  | .left => .x4
  | .right => x5

def BoundsSide.loadSite : BoundsSide → Site
  | .left => 5
  | .right => 10

def BoundsSide.subSite : BoundsSide → Site
  | .left => 6
  | .right => 11

def BoundsSide.offGuard : BoundsSide → Site
  | .left => 7
  | .right => 12

def BoundsSide.cmpSite : BoundsSide → Site
  | .left => 8
  | .right => 13

def BoundsSide.lenGuard : BoundsSide → Site
  | .left => 9
  | .right => 14

def BoundsSide.nextSite : BoundsSide → Site
  | .left => 10
  | .right => 15

def BoundsSide.extent (side : BoundsSide) (s : State) : Address :=
  s.mem.read64 (s.readReg64 .x0 + side.offset)

def BoundsSide.start (side : BoundsSide) (s : State) : Address :=
  s.mem.read64 (s.readReg64 .x0 + side.offset + 8#64)

def BoundsSide.length (side : BoundsSide) (s : State) : Address :=
  s.readReg64 side.lengthReg

def BoundsSide.badOffset (side : BoundsSide) (s : State) : Prop :=
  (side.extent s).toNat < (side.start s).toNat

def BoundsSide.badLength (side : BoundsSide) (s : State) : Prop :=
  (side.extent s - side.start s).toNat < (side.length s).toNat

instance (side : BoundsSide) (s : State) : Decidable (side.badOffset s) := by
  unfold BoundsSide.badOffset
  infer_instance

instance (side : BoundsSide) (s : State) : Decidable (side.badLength s) := by
  unfold BoundsSide.badLength
  infer_instance

def BoundsSide.events (side : BoundsSide) (base : Address) (s : State) : List Event :=
  [(pcAt base side.loadSite, [⟨s.readReg64 .x0 + side.offset, 8, false⟩,
      ⟨s.readReg64 .x0 + side.offset + 8#64, 8, false⟩]),
    (pcAt base side.subSite, []), (pcAt base side.offGuard, [])] ++
    if side.badOffset s then [] else [(pcAt base side.cmpSite, []), (pcAt base side.lenGuard, [])]

def BoundsSide.afterSub (side : BoundsSide) (s : State) : State :=
  ((s.writeReg64 x6 (side.extent s - side.start s)).writeReg64 x7 (side.start s))
    |>.setPState (compareFlags (side.extent s) (side.start s))

def BoundsSide.exit (side : BoundsSide) (base : Address) (s : State) : State :=
  let t := side.afterSub s
  if side.badOffset s then t.setPC (pcAt base 18) else
    (t.setPState (compareFlags (side.extent s - side.start s) (side.length s))).setPC
      (if side.badLength s then pcAt base 18 else pcAt base side.nextSite)

theorem BoundsSide.bad_iff (side : BoundsSide) (s : State) :
    side.badOffset s ∨ side.badLength s ↔
      (side.extent s).toNat < (side.start s).toNat + (side.length s).toNat := by
  unfold badOffset badLength
  by_cases h : (side.extent s).toNat < (side.start s).toNat
  · simp [h]
    omega
  · have bounds := Nat.le_of_not_gt h
    rw [BitVec.toNat_sub_of_le bounds]
    omega

set_option linter.unusedSimpArgs false in
theorem validateSide {base : Address} {s : State} (side : BoundsSide)
    (image : ImageLoaded base s.mem) (pc : s.pc = pcAt base side.loadSite)
    (live : s.status = .Running)
    (r0 : s.mem.canRead (s.readReg64 .x0 + side.offset) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x0 + side.offset + 8#64) 8 = true) :
    Run base (side.events base s) s (side.exit base s) := by
  let loaded := ((s.writeReg64 x6 (side.extent s)).writeReg64 x7 (side.start s)).advancePC
  have loadEffect : (program base).evalInst instructions[side.loadSite.val]! s = loaded :=
    load_pair (show LoadPair side.loadSite x6 x7 side.offset from by
      cases side <;> first | exact .leftDescriptor | exact .rightDescriptor) base s r0 r1
  have loadStep := single image side.loadSite live pc loadEffect
  have loadPC : loaded.pc = pcAt base side.subSite := by
    change s.pc + 4#64 = _
    rw [pc]
    cases side <;> simp only [BoundsSide.loadSite, BoundsSide.subSite, pcAt, BitVec.add_assoc] <;> rfl
  have loadAccess : accessAt s side.loadSite =
      [⟨s.readReg64 .x0 + side.offset, 8, false⟩,
       ⟨s.readReg64 .x0 + side.offset + 8#64, 8, false⟩] := by
    cases side <;> simp [BoundsSide.loadSite, BoundsSide.offset, accessAt, BitVec.add_assoc]
  rw [pc, loadAccess] at loadStep
  let sub := (side.afterSub s).setPC (pcAt base side.offGuard)
  have subEffect : (program base).evalInst instructions[side.subSite.val]! loaded = sub := by
    have effect := compare
      (show FlagSite side.subSite x6 x6 x7 from by cases side <;> first | exact .leftOffset | exact .rightOffset)
      base loaded
    rw [effect]
    have next : loaded.pc + 4#64 = pcAt base side.offGuard := by
      rw [loadPC]
      cases side <;> simp only [BoundsSide.subSite, BoundsSide.offGuard, pcAt, BitVec.add_assoc] <;> rfl
    simp [sub, BoundsSide.afterSub, State.advancePC, State.setPC, State.setPState, next,
      loaded, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, x6, x7]
    constructor
    · funext i
      by_cases first : i = 6#5 <;> by_cases second : i = 7#5 <;> simp_all
    · exact next
  have subStep := single (s := loaded) image side.subSite live loadPC subEffect
  have subAccess : accessAt loaded side.subSite = [] := by cases side <;> rfl
  rw [loadPC, subAccess] at subStep
  let offsetExit := (side.afterSub s).setPC
    (if side.badOffset s then pcAt base 18 else pcAt base side.cmpSite)
  have offEffect : (program base).evalInst instructions[side.offGuard.val]! sub = offsetExit := by
    let disp : Address := match side with | .left => 44 | .right => 24
    have kind : Guard side.offGuard disp := by cases side <;> first | exact .leftOffset | exact .rightOffset
    rw [branch_below kind base sub _ _ (show sub.pstate = compareFlags (side.extent s) (side.start s) from rfl)]
    change (if side.badOffset s then sub.setPC (sub.pc + disp) else sub.advancePC) = _
    by_cases bad : side.badOffset s
    · rw [if_pos bad]
      have target : pcAt base side.offGuard + disp = pcAt base 18 := by
        cases side <;> simp [disp, BoundsSide.offGuard, pcAt, BitVec.add_assoc] <;> rfl
      simp only [offsetExit, if_pos bad, sub, State.setPC, target]
    · rw [if_neg bad]
      have target : pcAt base side.offGuard + 4#64 = pcAt base side.cmpSite := by
        cases side <;> simp only [BoundsSide.offGuard, BoundsSide.cmpSite, pcAt, BitVec.add_assoc] <;> rfl
      simp only [offsetExit, if_neg bad, sub, State.advancePC, State.setPC, target]
  have offStep := single (s := sub) image side.offGuard live rfl offEffect
  have offAccess : accessAt sub side.offGuard = [] := by cases side <;> rfl
  have subPC : sub.pc = pcAt base side.offGuard := rfl
  rw [subPC, offAccess] at offStep
  have checks := loadStep.trans (subStep.trans offStep)
  by_cases bad : side.badOffset s
  · simpa only [BoundsSide.events, BoundsSide.exit, offsetExit, if_pos bad, List.append_nil] using checks
  · have offPC : offsetExit.pc = pcAt base side.cmpSite := by
      simp only [offsetExit, State.setPC, if_neg bad]
    let compared := (offsetExit.setPState
      (compareFlags (side.extent s - side.start s) (side.length s))).setPC (pcAt base side.lenGuard)
    have cmpEffect : (program base).evalInst instructions[side.cmpSite.val]! offsetExit = compared := by
      have effect := compare (show FlagSite side.cmpSite .xzr x6 side.lengthReg from by
        cases side <;> first | exact .leftLength | exact .rightLength) base offsetExit
      rw [effect]
      have target : offsetExit.pc + 4#64 = pcAt base side.lenGuard := by
        rw [offPC]
        cases side <;> simp only [BoundsSide.cmpSite, BoundsSide.lenGuard, pcAt, BitVec.add_assoc] <;> rfl
      have readSix : offsetExit.readReg64 x6 = side.extent s - side.start s := by
        simp [offsetExit, BoundsSide.afterSub, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, State.setPC, State.setPState, x6, x7]
      have readLen : offsetExit.readReg64 side.lengthReg = side.length s := by
        cases side <;> simp [offsetExit, BoundsSide.afterSub, BoundsSide.length,
          BoundsSide.lengthReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
          State.setPC, State.setPState, x6, x7, x5]
      simp [compared, State.writeReg64, State.advancePC, State.setPC, State.setPState, target, readSix, readLen]
    have cmpStep := single (s := offsetExit) image side.cmpSite
      (by simpa only [offsetExit, State.setPC, BoundsSide.afterSub, State.setPState, State.writeReg64] using live)
      offPC cmpEffect
    have cmpAccess : accessAt offsetExit side.cmpSite = [] := by cases side <;> rfl
    rw [offPC, cmpAccess] at cmpStep
    have lenEffect : (program base).evalInst instructions[side.lenGuard.val]! compared = side.exit base s := by
      let disp : Address := match side with | .left => 36 | .right => 16
      have kind : Guard side.lenGuard disp := by cases side <;> first | exact .leftLength | exact .rightLength
      rw [branch_below kind base compared _ _ (show compared.pstate =
        compareFlags (side.extent s - side.start s) (side.length s) from rfl)]
      change (if side.badLength s then compared.setPC (compared.pc + disp) else compared.advancePC) = _
      by_cases short : side.badLength s
      · rw [if_pos short]
        have target : pcAt base side.lenGuard + disp = pcAt base 18 := by
          cases side <;> simp [disp, BoundsSide.lenGuard, pcAt, BitVec.add_assoc] <;> rfl
        simp only [BoundsSide.exit, if_neg bad, if_pos short, compared, offsetExit, State.setPC,
          State.setPState, target]
      · rw [if_neg short]
        have target : pcAt base side.lenGuard + 4#64 = pcAt base side.nextSite := by
          cases side <;> simp only [BoundsSide.lenGuard, BoundsSide.nextSite, pcAt, BitVec.add_assoc] <;> rfl
        simp only [BoundsSide.exit, if_neg bad, if_neg short, compared, offsetExit, State.setPC,
          State.setPState, State.advancePC, target]
    have lenStep := single (s := compared) image side.lenGuard
      (by simpa only [compared, offsetExit, State.setPC, BoundsSide.afterSub, State.setPState,
        State.writeReg64] using live) rfl lenEffect
    have lenAccess : accessAt compared side.lenGuard = [] := by cases side <;> rfl
    have cmpPC : compared.pc = pcAt base side.lenGuard := rfl
    rw [cmpPC, lenAccess] at lenStep
    simpa only [BoundsSide.events, if_neg bad] using checks.trans (cmpStep.trans lenStep)

end Libp2p.ByteComparison.ARM64
