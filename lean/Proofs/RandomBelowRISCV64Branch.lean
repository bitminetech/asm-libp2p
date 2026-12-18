import Models.RandomBelowRISCV64
import UpstreamSHA.Proofs.RISCV64.SailFullCall

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option linter.unusedSimpArgs false in
theorem jump_fields (imm : BitVec 20) :
    Sail.BitVec.extractLsb (jumpWord imm) 6 0 = 0x6f#7 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 11 7 = 1#5 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 31 31 = imm.extractLsb' 19 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 30 21 = imm.extractLsb' 0 10 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 20 20 = imm.extractLsb' 10 1 ∧
    Sail.BitVec.extractLsb (jumpWord imm) 19 12 = imm.extractLsb' 11 8 := by
  simp (config := {decide := true}) only [jumpWord, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]
  simp only [Nat.reduceSub, Nat.reduceAdd, BitVec.extractLsb'_eq_self, true_and]

theorem jump_decode (m : Machine) (imm : BitVec 20)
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


end Libp2p.RandomBelow.RISCV64
