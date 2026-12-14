import Proofs.EventRoomARM64Classify
import Proofs.EventRoomARM64Finish

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry ambient)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

private abbrev r : BitVec 5 → Reg := .gpr

theorem add (a b : Addr) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem sub (a b : Addr) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  change 1#64 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem regAfter {s : State} {i : BitVec 5} (v p : Addr) (real : i ≠ 31#5) :
    ((s.writeReg64 (.gpr i) v).setPC p).readReg64 (.gpr i) = v := by
  simp [State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write, real]

theorem next_reg {base : Addr} {s : State} {i : Nat} {reg : Reg} {word : Addr}
    (pc : s.pc = sitePC base i) :
    (s.writeReg64 reg word).advancePC = (s.writeReg64 reg word).setPC (sitePC base (i+1)) := by
  change (s.writeReg64 reg word).setPC (s.pc + 4#64) = _
  rw [pc, pc_next]

inductive Scaled where
  | receive | peers

def Scaled.pc : Scaled → Nat
  | .receive => 15
  | .peers => 21

def Scaled.kind : Scaled → Addr
  | .receive => 4
  | .peers => 21

def Scaled.register : Scaled → Reg
  | .receive => .x1
  | .peers => .x0

def Scaled.disp : Scaled → Addr
  | .receive => 24
  | .peers => 1336

def Scaled.target (form : Scaled) (s : State) : Addr :=
  match form with
  | .receive => eventAddress s + form.disp
  | .peers => stateAddress s + form.disp

def Scaled.constant : Scaled → BitVec 12
  | .receive => 64
  | .peers => 288

def Scaled.jump : Scaled → Nat
  | .receive => 16
  | .peers => 10

def scaledState (base : Addr) (form : Scaled) (s t : State) : State :=
  (t.writeReg64 (r 6) ((s.mem.read64 (form.target s) <<< 4) + form.constant.zeroExtend 64)).setPC (sitePC base 34)

theorem scaled_reference (form : Scaled) (s : State) (tag : kind s = form.kind) :
    (scaledState base form s t).readReg64 (.gpr 6#5) = result s := by
  cases form with
  | receive =>
    have natural := (tagNat _ 4 (by decide)).mpr tag
    change ((t.writeReg64 (.gpr 6#5) ((s.mem.read64 (eventAddress s + 24#64) <<< (4 : Nat)) +
      64#64)).setPC (sitePC base 34)).readReg64 (.gpr 6#5) = _
    rw [regAfter _ _ (by decide), scaled _ 64]
    unfold result
    change _ = BitVec.ofNat 64 (bytesNeeded (input s))
    simp only [bytesNeeded, input, natural]
    rfl
  | peers =>
    have natural := (tagNat _ 21 (by decide)).mpr tag
    change ((t.writeReg64 (.gpr 6#5) ((s.mem.read64 (stateAddress s + 1336#64) <<< (4 : Nat)) +
      288#64)).setPC (sitePC base 34)).readReg64 (.gpr 6#5) = _
    rw [regAfter _ _ (by decide), scaled _ 288]
    unfold result
    change _ = BitVec.ofNat 64 (bytesNeeded (input s))
    simp only [bytesNeeded, input, natural, partialBase]
    rfl

theorem scaled_executes {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (form : Scaled) (tag : kind s = form.kind) (pc : t.pc = sitePC base form.pc) :
    Retires (program base)
      ([form.pc, form.pc+1, form.pc+2, form.pc+3].map (evt base s)) t (scaledState base form s t) := by
  have allowed : t.mem.canRead (form.target s) 8 = true := by
    rw [snap.mem]
    obtain ⟨_, valid, _⟩ := entry.valid
    cases form with
    | receive =>
      have fits := (valid.event.received ((tagNat _ 4 (by decide)).mpr tag)).1
      exact eventGrant entry (offset := 24) (by change 32 + (count s).toNat ≤ (size s).toNat at fits; omega)
    | peers =>
      have fit := (valid.peers ((tagNat _ 21 (by decide)).mpr tag)).footprint.1
      exact stateGrant entry (offset := 1336) fit
  let word := s.mem.read64 (form.target s)
  let a := (t.writeReg64 (r 6) word).setPC (sitePC base (form.pc+1))
  let b := (a.writeReg64 (r 6) (word <<< 4)).setPC (sitePC base (form.pc+2))
  let c := (b.writeReg64 (r 6) ((word <<< 4) + form.constant.zeroExtend 64)).setPC
    (sitePC base (form.pc+3))
  have info : form.pc + 3 < 37 := by cases form <;> decide
  let i0 : Fin 37 := ⟨form.pc, by omega⟩
  let i1 : Fin 37 := ⟨form.pc+1, by omega⟩
  let i2 : Fin 37 := ⟨form.pc+2, by omega⟩
  let i3 : Fin 37 := ⟨form.pc+3, info⟩
  have snapA := (snap.write 6#5 word (by decide) (by decide) (by decide)).setPC (sitePC base (form.pc+1))
  have snapB := (snapA.write 6#5 (word <<< 4) (by decide) (by decide) (by decide)).setPC (sitePC base (form.pc+2))
  have snapC := (snapB.write 6#5 ((word <<< 4) + form.constant.zeroExtend 64)
    (by decide) (by decide) (by decide)).setPC (sitePC base (form.pc+3))
  have h0 : Retires (program base) [evt base s form.pc] t a := by
    have addr : t.readReg64 form.register + form.disp = form.target s := by
      cases form with
      | receive => exact congrArg (· + 24#64) snap.event
      | peers => exact congrArg (· + 1336#64) snap.state
    exact retiring_load entry snap i0 (r 6) form.register form.disp (form.target s)
      (by cases form <;> rfl) pc (by cases form <;> decide) addr allowed (by cases form <;> rfl)
  have h1 : Retires (program base) [evt base s (form.pc+1)] a b := by
    apply pure entry snapA i1 (op := .bitfield .W64 .UBFM (r 6) (r 6) 60 59)
      (by cases form <;> rfl) rfl trivial rfl (by cases form <;> rfl)
    change (a.writeReg64 (r 6) (evalBitfield .W64 .UBFM (a.readReg64 (r 6)) (a.readReg64 (r 6)) 60 59)).advancePC = _
    rw [scaleWord, regAfter _ _ (by decide), next_reg (rfl : a.pc = sitePC base (form.pc+1))]
  have h2 : Retires (program base) [evt base s (form.pc+2)] b c := by
    apply pure entry snapB i2 (op := .addSubImm .W64 .ADD (r 6) (r 6) form.constant false)
      (by cases form <;> rfl) rfl trivial rfl (by cases form <;> rfl)
    change (b.writeReg64 (r 6) ((AddWithCarry64 (b.readReg64 (r 6)) (form.constant.zeroExtend 64) false).1)).advancePC = _
    rw [add, regAfter _ _ (by decide), next_reg (rfl : b.pc = sitePC base (form.pc+2))]
  have h3 : Retires (program base) [evt base s (form.pc+3)] c (scaledState base form s t) := by
    apply pure entry snapC i3 (op := .b (BitVec.ofNat 64 (4 * form.jump)))
      (by cases form <;> rfl) rfl trivial rfl (by cases form <;> rfl)
    change c.setPC (sitePC base (form.pc+3) + BitVec.ofNat 64 (4 * form.jump)) = _
    rw [pc_add]
    have destination : form.pc + 3 + form.jump = 34 := by cases form <;> decide
    rw [destination]
    simp [c, b, a, scaledState, word, r, State.setPC, State.writeReg64, RegFile.write]
    funext i
    split <;> simp_all
  exact h0.append (h1.append (h2.append h3))

end Libp2p.EventRoom.ARM64
