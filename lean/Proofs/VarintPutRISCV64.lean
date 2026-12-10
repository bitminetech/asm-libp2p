import Models.VarintPutRISCV64

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail

def put (s : Machine) (r : Register) (v : RegisterType r) : Machine :=
  { s with regs := s.regs.insert r v }

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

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

/-- A granted eight-byte little-endian load supplies the input value. -/
theorem execute_load (s : Machine) (word : BitVec 64)
    (read : (vmem_read (.Regidx 10) 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (execute_LOAD 0 (.Regidx 10) (.Regidx 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 word) := by
  have granted : (vmem_read (.Regidx 10) (sign_extend (m := 64) (0 : BitVec 12))
      8 (.Load .Data) false false false).run s = .ok (.Ok word) s := read
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, asserted, granted]
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  rw [extension]
  rfl

/-- A continued loop shifts the value right by seven bits. -/
theorem execute_shift (s : Machine) (a : BitVec 64) (known : s.regs.get? .x12 = some a) :
    (execute_SHIFTIOP 7 (.Regidx 12) (.Regidx 12) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x12 (a >>> 7)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem execute_threshold (s : Machine) :
    (execute_ITYPE 128 (.Regidx 0) (.Regidx 14) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x14 128#64) := rfl

theorem execute_zero (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

/-- Advance the byte cursor by one. -/
theorem execute_increment (s : Machine) (a : BitVec 64) (known : s.regs.get? .x13 = some a) :
    (execute_ITYPE 1 (.Regidx 13) (.Regidx 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 13)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

/-- Set the continuation bit in the byte to be written. -/
theorem execute_continued_byte (s : Machine) (a : BitVec 64) (known : s.regs.get? .x12 = some a) :
    (execute_ITYPE 128 (.Regidx 12) (.Regidx 10) .ORI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a ||| 128#64)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

/-- A granted eight-byte store writes the length selected by x13. -/
theorem execute_store (s after : Machine) (word : BitVec 64)
    (known : s.regs.get? .x13 = some word)
    (write : (vmem_write (.Regidx 11) 0#64 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 (.Regidx 13) (.Regidx 11) 8).run s =
      .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 13)).run s = .ok word s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 word known]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl


/-- A granted byte write stores the low eight bits of the selected register. -/
theorem execute_store_byte (s after : Machine) (src : regidx) (word : BitVec 64)
    (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write (.Regidx 13) 0#64 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE 0 src (.Regidx 13) 1).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      word.truncate 8 := by
    change (word.extractLsb' 0 8).setWidth 8 = word.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read, imm]
  erw [low, write]
  rfl

/-- Each prologue clear writes one eight-byte zero word at its fixed offset. -/
theorem execute_clear (s after : Machine) (offset : BitVec 12)
    (write : (vmem_write (.Regidx 11) (sign_extend (m := 64) offset) 8 0#64
      (.Store .Data) false false false).run s = .ok (.Ok true) after) :
    (execute_STORE offset (.Regidx 0) (.Regidx 11) 8).run s = .ok (.Retire_Success ()) after := by
  have read : (rX_bits (.Regidx 0)).run s = .ok 0#64 s := rfl
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [write]
  rfl

private theorem permit_jump (s : Machine) (target : BitVec 64)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (jump_to target).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have lift_sail {α β : Type} (a : SailM α) :
      (monadLift a : SailME β α) = ExceptT.lift a := rfl
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [jump_to, ext_control_check_pc, aligned, PreSail.assert, SailME.run,
    PreSail.PreSailME.run, liftM, lift_sail, beq_self_eq_true, if_true, ExceptT.run_bind,
    ExceptT.run_pure, ExceptT.run_lift, run_map, run_bind, run_pure, next, compressed,
    LeanRV64D.Functions.not, RETIRE_SUCCESS, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]

set_option linter.unusedSimpArgs false in
/-- The unsigned comparison branches to the output when the value is below 128. -/
theorem execute_branch (s : Machine) (pc value : BitVec 64)
    (atPC : s.regs.get? .PC = some pc)
    (atValue : s.regs.get? .x12 = some value) (atThreshold : s.regs.get? .x14 = some 128#64)
    (aligned : Sail.BitVec.access (pc + 18#64) 0 = 0#1) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE 18 (.Regidx 14#5) (.Regidx 12#5) .BLTU).run s =
      .ok (.Retire_Success ()) (if value.toNat < 128 then put s .nextPC (pc + 18#64) else s) := by
  have reada : (rX_bits (.Regidx 12#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 value atValue]
  have readb : (rX_bits (.Regidx 14#5)).run s = .ok 128#64 s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 128#64 atThreshold]
  have immediate : sign_extend (m := 64) 18#13 = 18#64 := rfl
  have branch := permit_jump s (pc + 18#64) aligned compressed
  by_cases take : value.toNat < 128 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, immediate, branch, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]


/-- Scalar relative jumps follow the sign-extended immediate from the current PC. -/
theorem execute_relative_jump (s : Machine) (current next target : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (destination : current + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump : (jump_to (current + sign_extend (m := 64) imm)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
    rw [destination]
    exact permit_jump s target aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC current atPC, jump]
  rfl

/-- The compressed return follows the aligned link register. -/
theorem execute_return (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, landing]
  have zeroOffset : (sign_extend (m := 64) (0 : BitVec 12)) = 0#64 := rfl
  have mask : Sail.BitVec.update target 0 0#1 = target := by
    have hMask : Sail.BitVec.update target 0 0#1 = target &&& ~~~1#64 := by
      simp [Sail.BitVec.update, Sail.BitVec.updateSubrange', BitVec.and_comm]
    rw [hMask]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have lsb : target.getLsbD 0 = false := by
      change BitVec.ofBool (target.getLsbD 0) = 0#1 at aligned
      cases h : target.getLsbD 0 <;> simp_all
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one]
    by_cases zero : i = 0
    · subst i
      rw [lsb]
      rfl
    · simp [zero, hi]
  simp only [execute_JALR, run_bind, run_pure, elp, nr, rd, zeroOffset, BitVec.add_zero, mask,
    permit_jump s target aligned compressed]
  rfl


/-- Form the output-byte cursor. -/
theorem execute_cursor (s : Machine) (out : BitVec 64) (known : s.regs.get? .x11 = some out) :
    (execute_ITYPE 8 (.Regidx 11) (.Regidx 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (out + 8#64)) := by
  have read : (rX_bits (.Regidx 11)).run s = .ok out s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 out known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

/-- Compute the output cursor's distance from the output base. -/
theorem execute_subtract (s : Machine) (cursor out : BitVec 64)
    (atCursor : s.regs.get? .x13 = some cursor) (atOut : s.regs.get? .x11 = some out) :
    (execute_RTYPE (.Regidx 11) (.Regidx 13) (.Regidx 13) .SUB).run s =
      .ok (.Retire_Success ()) (put s .x13 (cursor - out)) := by
  have readCursor : (rX_bits (.Regidx 13)).run s = .ok cursor s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 cursor atCursor]
  have readOut : (rX_bits (.Regidx 11)).run s = .ok out s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 out atOut]
  simp only [execute_RTYPE, run_bind, readCursor, readOut, run_pure]
  rfl

set_option maxRecDepth 100000 in
theorem execute_subtract_prefix (s : Machine) (distance : BitVec 64)
    (known : s.regs.get? .x13 = some distance) :
    (execute_ITYPE (-8) (.Regidx 13) (.Regidx 13) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x13 (distance - 8#64)) := by
  have read : (rX_bits (.Regidx 13)).run s = .ok distance s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 distance known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  have imm : sign_extend (m := 64) (-8 : BitVec 12) = -8#64 := by decide +kernel
  rw [imm]
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := by simp [put]

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- Retirement follows the Sail effect and the instruction's encoded width. -/
theorem retire_site {s updated : Machine} (site : Site)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar (lower site.instr)).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, effect, run_tick _ _ atNext, run_pure]

end Libp2p.VarintPut.RISCV64
