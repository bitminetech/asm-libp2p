import Models.StreamHandleRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.StreamHandle.RISCV64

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
  change (encdec_compressed_backwards 0x1101).run m = .ok (.C_ADDI (-32, .Regidx 2)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0xec06).run m = .ok (.C_SDSP (3, .Regidx 1)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards 0x0005b283).run m = .ok (.LOAD (0, .Regidx 11, .Regidx 5, false, 8)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0xe016).run m = .ok (.C_SDSP (0, .Regidx 5)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards 0x52053283).run m = .ok (.LOAD (1312, .Regidx 10, .Regidx 5, false, 8)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0xe416).run m = .ok (.C_SDSP (1, .Regidx 5)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards 0x001d32b7).run m = .ok (.UTYPE (0x1d3, .Regidx 5, .LUI)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards 0x7a728293).run m = .ok (.ITYPE (1959, .Regidx 5, .Regidx 5, .ADDI)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0x02b2).run m = .ok (.C_SLLI (12, .Regidx 5)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards 0xf4e28293).run m = .ok (.ITYPE (-178, .Regidx 5, .Regidx 5, .ADDI)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0xe816).run m = .ok (.C_SDSP (2, .Regidx 5)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0x858a).run m = .ok (.C_MV (.Regidx 11, .Regidx 2)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_backwards (jumpWord immediate)).run m = .ok (.JAL (jumpOffset immediate, .Regidx 1)) m
  exact jump_decode m _ landingPads

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
private theorem decode13 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (siteAt 13).encoding.decode.run m = .ok (siteAt 13).instr m := by
  change (encdec_compressed_backwards 0x60e2).run m = .ok (.C_LDSP (3, .Regidx 1)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0x6105).run m = .ok (.C_ADDI16SP (2)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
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
  change (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (.Regidx 1)) m
  first | unfold encdec_compressed_backwards | unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
    compressed, landingPads, pause_enabled, ↓reduceIte]
  try rfl

theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
    execute site.instr = Handle.RISCV64.executeScalar site.scalar := by
  have shape := scalar_at member
  cases kind : site.encoding with
  | compressed word =>
    rw [kind] at shape
    simp only [execute, shape]
  | base word =>
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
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
    (effect : (Handle.RISCV64.executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]


end Libp2p.StreamHandle.RISCV64
