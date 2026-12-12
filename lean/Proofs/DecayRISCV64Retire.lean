import Proofs.DecayRISCV64Expansion
import Proofs.RISCV64LinuxRAM

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.RISCV64.LinuxRAM (put run_read run_bind run_pure run_tick run_next_pc permit_jump)

theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, execute_linked_site member,
    effect, run_tick _ _ atNext, run_pure]

def registerResult (op : rop) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .ADD => a + b
  | .SUB => a - b
  | .SLT => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .AND => a &&& b
  | .OR => a ||| b
  | .XOR => a ^^^ b
  | .SLL => Sail.shift_bits_left a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRL => Sail.shift_bits_right a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRA => shift_bits_right_arith a (Sail.BitVec.extractLsb b ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def immediateResult (op : iop) (a : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  let b := sign_extend (m := 64) imm
  match op with
  | .ADDI => a + b
  | .SLTI => zero_extend (m := 64) (bool_to_bit (zopz0zI_s a b))
  | .SLTIU => zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b))
  | .ANDI => a &&& b
  | .ORI => a ||| b
  | .XORI => a ^^^ b

def shiftResult (op : sop) (a : BitVec 64) (imm : BitVec 6) : BitVec 64 :=
  match op with
  | .SLLI => Sail.shift_bits_left a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRLI => Sail.shift_bits_right a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)
  | .SRAI => shift_bits_right_arith a (Sail.BitVec.extractLsb imm ((LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0)

def branchTaken (op : bop) (a b : BitVec 64) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BLT => zopz0zI_s a b
  | .BGE => zopz0zKzJ_s a b
  | .BLTU => zopz0zI_u a b
  | .BGEU => zopz0zKzJ_u a b

theorem execute_register (s after : Machine) (lhs rhs dst : regidx) (op : rop) (a b : BitVec 64)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (write : (wX_bits dst (registerResult op a b)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_RTYPE, registerResult, run_bind, run_pure, left, right, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_immediate (s after : Machine) (src dst : regidx) (op : iop) (a : BitVec 64) (imm : BitVec 12)
    (read : (rX_bits src).run s = .ok a s)
    (write : (wX_bits dst (immediateResult op a imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_ITYPE, immediateResult, run_bind, run_pure, read, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_shift (s after : Machine) (src dst : regidx) (op : sop) (a : BitVec 64) (imm : BitVec 6)
    (read : (rX_bits src).run s = .ok a s)
    (write : (wX_bits dst (shiftResult op a imm)).run s = .ok () after) :
    (execute_SHIFTIOP imm src dst op).run s = .ok (.Retire_Success ()) after := by
  cases op <;> simp only [execute_SHIFTIOP, shiftResult, run_bind, run_pure, read, RETIRE_SUCCESS] at write ⊢ <;> rw [write]

theorem execute_branch (s : Machine) (lhs rhs : regidx) (op : bop) (a b pc : BitVec 64) (imm : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhs lhs op).run s = .ok (.Retire_Success ())
      (if branchTaken op a b then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  cases op <;> simp only [execute_BTYPE, branchTaken, run_bind, run_pure, left, right, RETIRE_SUCCESS] <;>
    split <;> simp only [run_bind, run_read _ .PC _ atPC, jump, run_pure]

theorem execute_load (s after : Machine) (src dst : regidx) (word : BitVec 64)
    (read : (vmem_read src 0#64 8 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (write : (wX_bits dst word).run s = .ok () after) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) after := by
  have asserted : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  have extension : extend_value false word = word := by
    change word.signExtend 64 = word
    simp
  have offset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD, run_bind, asserted, offset, read, extension, write, run_pure, RETIRE_SUCCESS]

theorem execute_store (s after : Machine) (src dst : regidx) (word : BitVec 64)
    (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst 0#64 8 word (.Store .Data) false false false).run s = .ok (.Ok true) after) :
    (execute_STORE 0 src dst 8).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  have offset : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read, offset]
  erw [low, write]
  rfl

theorem execute_upper (s after : Machine) (dst : regidx) (imm : BitVec 20)
    (write : (wX_bits dst (sign_extend (m := 64) (imm ++ 0#12))).run s = .ok () after) :
    (execute_UTYPE imm dst .LUI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_UTYPE, run_bind, run_pure, write, RETIRE_SUCCESS]

theorem execute_unlinked_jump (s : Machine) (pc next : BitVec 64) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm zreg).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have jump := permit_jump s _ aligned compressed
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, jump]
  rfl

theorem mulhi_value (a b : BitVec 64) :
    mult_to_bits_half .Unsigned .Unsigned a b .High =
      BitVec.ofNat 64 (a.toNat * b.toNat / 2^64) := by
  change ((BitVec.ofInt 129 ((a.toNat : Int) * (b.toNat : Int))).extractLsb' 0 128).extractLsb' 64 64 = _
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have fit : a.toNat * b.toNat < 2^128 := by
    change a.toNat * b.toNat < 2^64 * 2^64
    exact Nat.mul_lt_mul_of_lt_of_le a.isLt (Nat.le_of_lt b.isLt) (by decide)
  rw [Nat.mod_eq_of_lt (show a.toNat * b.toNat < 2^129 by omega), Nat.mod_eq_of_lt fit]

private theorem mullo_value (a b : BitVec 64) :
    mult_to_bits_half .Signed .Signed a b .Low = a * b := by
  have lower (n : Int) :
      ((BitVec.ofInt 129 n).extractLsb' 0 128).extractLsb' 0 64 = BitVec.ofInt 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofInt]
    omega
  change ((BitVec.ofInt 129 (a.toInt * b.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  rw [lower, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem execute_mulhi (s after : Machine) (lhs rhs dst : regidx) (a b : BitVec 64)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (write : (wX_bits dst (BitVec.ofNat 64 (a.toNat * b.toNat / 2^64))).run s = .ok () after) :
    (execute_MUL rhs lhs dst ⟨.High, .Unsigned, .Unsigned⟩).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, left, right, run_pure, RETIRE_SUCCESS]
  rw [show mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Unsigned .Unsigned a b .High = _ from mulhi_value a b,
    write]

theorem execute_mullo (s after : Machine) (lhs rhs dst : regidx) (a b : BitVec 64)
    (left : (rX_bits lhs).run s = .ok a s) (right : (rX_bits rhs).run s = .ok b s)
    (write : (wX_bits dst (a * b)).run s = .ok () after) :
    (execute_MUL rhs lhs dst ⟨.Low, .Signed, .Signed⟩).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, left, right, run_pure, RETIRE_SUCCESS]
  rw [show mult_to_bits_half (l := LeanRV64D.Functions.xlen) .Signed .Signed a b .Low = _ from mullo_value a b,
    write]

theorem execute_return (s : Machine) (target next : BitVec 64)
    (atLink : s.regs.get? .x1 = some target) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access target 0 = 0#1) (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLandingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have rd : (rX_bits (.Regidx 1)).run s = .ok target s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 target atLink]
  have elp : (update_elp_state (.Regidx 1)).run s = .ok () s := by
    simp [update_elp_state, noLandingPads]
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

end Libp2p.Decay.RISCV64
