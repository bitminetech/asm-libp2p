import Models.QAckedRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.QAcked.RISCV64

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinuxRAM (put)
open Handle.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpOffset)

variable [placement : Placement]

omit placement in
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

omit placement in
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

omit placement in
private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

omit placement in
/-- Scalar relative jumps follow the sign-extended immediate from the current PC. -/
private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

omit placement in
private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option linter.unusedSimpArgs false in
omit placement in
private theorem jump_fields (imm : BitVec 20) :
    Sail.BitVec.extractLsb (jumpWord imm) 6 0 = 0x6f#7 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 11 7 = 1#5 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 31 31 = imm.extractLsb' 19 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 30 21 = imm.extractLsb' 0 10 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 20 20 = imm.extractLsb' 10 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 19 12 = imm.extractLsb' 11 8 := by
  simp (config := {decide := true}) only [jumpWord, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.extractLsb'_eq_self, true_and]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
omit placement in
private theorem jump_decode (m : Machine) (imm : BitVec 20)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (jumpWord imm)).run m =
      .ok (.JAL (jumpOffset imm, .Regidx 1)) m := by
  obtain ⟨opcode, reg, sign, part0, part10, part11⟩ := jump_fields imm
  have neither : (Sail.BitVec.extractLsb (jumpWord imm) 14 0 ==
    0b110000000010011#15) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x13#7 by decide)
    rw [← opcode]
    simpa only [Sail.BitVec.extractLsb, BitVec.extractLsb,
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 7 ≤ 15), Nat.zero_add] using
      congrArg (fun w : BitVec 15 => w.extractLsb' 0 7) wrong
  have notHint : (Sail.BitVec.extractLsb (jumpWord imm) 19 0 == 0x00033#20) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x33#7 by decide)
    rw [← opcode]
    simpa only [Sail.BitVec.extractLsb, BitVec.extractLsb,
      BitVec.extractLsb'_extractLsb'_of_le (by decide : 0 + 7 ≤ 20), Nat.zero_add] using
      congrArg (fun w : BitVec 20 => w.extractLsb' 0 7) wrong
  have notPause : (jumpWord imm == 0x0100000f#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro wrong
    apply (show (0x6f#7) ≠ 0x0f#7 by decide)
    rw [← opcode]
    exact congrArg (fun w : BitVec 32 => w.setWidth 7) wrong
  have immediate : (show BitVec 20 from imm.extractLsb' 19 1 ++ imm.extractLsb' 11 8 ++
      imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) = imm := by
    have hi := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 1) (by decide : 19 = 11 + 8)
    have mid := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 9) (by decide : 11 = 10 + 1)
    have lo := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := imm) (len₂ := 10) (by decide : 10 = 0 + 10)
    exact (congrArg (fun x => x ++ imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) hi).trans
      ((congrArg (fun x => x ++ imm.extractLsb' 0 10) mid).trans
        (lo.trans BitVec.extractLsb'_eq_self))
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, neither, notHint, notPause,
    landingPads, pause_enabled, opcode, reg, sign, part0, part10, part11,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [show encdec_reg_backwards_matches 1#5 = true by rfl]
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    Bool.and_false, ↓reduceIte, Bool.true_and, beq_self_eq_true, Bool.false_eq_true, if_false]
  change EStateM.Result.ok (instruction.JAL ((imm.extractLsb' 19 1 ++ imm.extractLsb' 11 8 ++
    imm.extractLsb' 10 1 ++ imm.extractLsb' 0 10) ++ 0#1, .Regidx 1)) m = _
  exact congrArg (fun x => EStateM.Result.ok (instruction.JAL (x ++ 0#1, .Regidx 1)) m) immediate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode0 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 0).encoding.decode.run m = .ok (siteAt 0).instr m := by
  change (encdec_compressed_backwards 0x7119).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 1).encoding.decode.run m = .ok (siteAt 1).instr m := by
  change (encdec_compressed_backwards 0xe006).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode2 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 2).encoding.decode.run m = .ok (siteAt 2).instr m := by
  change (encdec_compressed_backwards 0xe422).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode3 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 3).encoding.decode.run m = .ok (siteAt 3).instr m := by
  change (encdec_compressed_backwards 0xe826).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode4 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 4).encoding.decode.run m = .ok (siteAt 4).instr m := by
  change (encdec_compressed_backwards 0xec4a).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode5 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 5).encoding.decode.run m = .ok (siteAt 5).instr m := by
  change (encdec_compressed_backwards 0xf04e).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode6 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 6).encoding.decode.run m = .ok (siteAt 6).instr m := by
  change (encdec_compressed_backwards 0xf452).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode7 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 7).encoding.decode.run m = .ok (siteAt 7).instr m := by
  change (encdec_compressed_backwards 0xf856).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 8).encoding.decode.run m = .ok (siteAt 8).instr m := by
  change (encdec_compressed_backwards 0xfc5a).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode9 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 9).encoding.decode.run m = .ok (siteAt 9).instr m := by
  change (encdec_compressed_backwards 0xe0de).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode10 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 10).encoding.decode.run m = .ok (siteAt 10).instr m := by
  change (encdec_compressed_backwards 0xe4e2).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode11 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 11).encoding.decode.run m = .ok (siteAt 11).instr m := by
  change (encdec_compressed_backwards 0xe8e6).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode12 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 12).encoding.decode.run m = .ok (siteAt 12).instr m := by
  change (encdec_compressed_backwards 0xecea).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode13 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 13).encoding.decode.run m = .ok (siteAt 13).instr m := by
  change (encdec_compressed_backwards 0xf0ee).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode14 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 14).encoding.decode.run m = .ok (siteAt 14).instr m := by
  change (encdec_compressed_backwards 0x84aa).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode15 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 15).encoding.decode.run m = .ok (siteAt 15).instr m := by
  change (encdec_compressed_backwards 0x892e).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode16 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 16).encoding.decode.run m = .ok (siteAt 16).instr m := by
  change (encdec_compressed_backwards 0x6088).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode17 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 17).encoding.decode.run m = .ok (siteAt 17).instr m := by
  change (encdec_compressed_backwards 0xf8aa).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode18 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 18).encoding.decode.run m = .ok (siteAt 18).instr m := by
  change (encdec_compressed_backwards 0x854a).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode19 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 19).encoding.decode.run m = .ok (siteAt 19).instr m := by
  change (encdec_compressed_backwards 0x188c).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode20 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 20).encoding.decode.run m = .ok (siteAt 20).instr m := by
  change (encdec_compressed_backwards 0x18b0).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

private theorem decode21 (m : Machine)
      (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
      (siteAt 21).encoding.decode.run m = .ok (siteAt 21).instr m :=
    jump_decode m immediate landingPads

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode22 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 22).encoding.decode.run m = .ok (siteAt 22).instr m := by
  change (encdec_compressed_backwards 0x7566).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode23 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 23).encoding.decode.run m = .ok (siteAt 23).instr m := by
  change (encdec_compressed_backwards 0xcd19).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode24 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 24).encoding.decode.run m = .ok (siteAt 24).instr m := by
  change (encdec_compressed_backwards 0x954a).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode25 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 25).encoding.decode.run m = .ok (siteAt 25).instr m := by
  change (encdec_backwards 0x16853283).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode26 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 26).encoding.decode.run m = .ok (siteAt 26).instr m := by
  change (encdec_backwards 0x0084b303).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode27 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 27).encoding.decode.run m = .ok (siteAt 27).instr m := by
  change (encdec_backwards 0x0062b3b3).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode28 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 28).encoding.decode.run m = .ok (siteAt 28).instr m := by
  change (encdec_backwards 0x406282b3).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode29 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 29).encoding.decode.run m = .ok (siteAt 29).instr m := by
  change (encdec_compressed_backwards 0x13fd).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode30 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 30).encoding.decode.run m = .ok (siteAt 30).instr m := by
  change (encdec_backwards 0x0072f2b3).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode31 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 31).encoding.decode.run m = .ok (siteAt 31).instr m := by
  change (encdec_backwards 0x16553423).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode32 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 32).encoding.decode.run m = .ok (siteAt 32).instr m := by
  change (encdec_compressed_backwards 0x4501).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode33 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 33).encoding.decode.run m = .ok (siteAt 33).instr m := by
  change (encdec_compressed_backwards 0x6082).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode34 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 34).encoding.decode.run m = .ok (siteAt 34).instr m := by
  change (encdec_compressed_backwards 0x6422).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode35 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 35).encoding.decode.run m = .ok (siteAt 35).instr m := by
  change (encdec_compressed_backwards 0x64c2).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode36 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 36).encoding.decode.run m = .ok (siteAt 36).instr m := by
  change (encdec_compressed_backwards 0x6962).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode37 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 37).encoding.decode.run m = .ok (siteAt 37).instr m := by
  change (encdec_compressed_backwards 0x7982).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode38 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 38).encoding.decode.run m = .ok (siteAt 38).instr m := by
  change (encdec_compressed_backwards 0x7a22).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode39 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 39).encoding.decode.run m = .ok (siteAt 39).instr m := by
  change (encdec_compressed_backwards 0x7ac2).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode40 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 40).encoding.decode.run m = .ok (siteAt 40).instr m := by
  change (encdec_compressed_backwards 0x7b62).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode41 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 41).encoding.decode.run m = .ok (siteAt 41).instr m := by
  change (encdec_compressed_backwards 0x6b86).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode42 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 42).encoding.decode.run m = .ok (siteAt 42).instr m := by
  change (encdec_compressed_backwards 0x6c26).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode43 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 43).encoding.decode.run m = .ok (siteAt 43).instr m := by
  change (encdec_compressed_backwards 0x6cc6).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode44 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 44).encoding.decode.run m = .ok (siteAt 44).instr m := by
  change (encdec_compressed_backwards 0x6d66).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode45 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 45).encoding.decode.run m = .ok (siteAt 45).instr m := by
  change (encdec_compressed_backwards 0x7d86).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode46 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 46).encoding.decode.run m = .ok (siteAt 46).instr m := by
  change (encdec_compressed_backwards 0x6109).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode47 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 47).encoding.decode.run m = .ok (siteAt 47).instr m := by
  change (encdec_compressed_backwards 0x8082).run m = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decode0 m compressed landingPads
  · exact decode1 m compressed landingPads
  · exact decode2 m compressed landingPads
  · exact decode3 m compressed landingPads
  · exact decode4 m compressed landingPads
  · exact decode5 m compressed landingPads
  · exact decode6 m compressed landingPads
  · exact decode7 m compressed landingPads
  · exact decode8 m compressed landingPads
  · exact decode9 m compressed landingPads
  · exact decode10 m compressed landingPads
  · exact decode11 m compressed landingPads
  · exact decode12 m compressed landingPads
  · exact decode13 m compressed landingPads
  · exact decode14 m compressed landingPads
  · exact decode15 m compressed landingPads
  · exact decode16 m compressed landingPads
  · exact decode17 m compressed landingPads
  · exact decode18 m compressed landingPads
  · exact decode19 m compressed landingPads
  · exact decode20 m compressed landingPads
  · exact decode21 m landingPads
  · exact decode22 m compressed landingPads
  · exact decode23 m compressed landingPads
  · exact decode24 m compressed landingPads
  · exact decode25 m compressed landingPads
  · exact decode26 m compressed landingPads
  · exact decode27 m compressed landingPads
  · exact decode28 m compressed landingPads
  · exact decode29 m compressed landingPads
  · exact decode30 m compressed landingPads
  · exact decode31 m compressed landingPads
  · exact decode32 m compressed landingPads
  · exact decode33 m compressed landingPads
  · exact decode34 m compressed landingPads
  · exact decode35 m compressed landingPads
  · exact decode36 m compressed landingPads
  · exact decode37 m compressed landingPads
  · exact decode38 m compressed landingPads
  · exact decode39 m compressed landingPads
  · exact decode40 m compressed landingPads
  · exact decode41 m compressed landingPads
  · exact decode42 m compressed landingPads
  · exact decode43 m compressed landingPads
  · exact decode44 m compressed landingPads
  · exact decode45 m compressed landingPads
  · exact decode46 m compressed landingPads
  · exact decode47 m compressed landingPads

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit placement in
private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [execute, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | rfl

omit placement in
private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := Discv5.RISCV64.LinuxRAM.read_put m r v

omit placement in
private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- A decoded site retires with its actual instruction width. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]


end Libp2p.QAcked.RISCV64
