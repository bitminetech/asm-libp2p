import Models.ShellLayoutX86_64
import Std.Tactic.BVDecide

namespace Libp2p.ShellLayout.X86_64

open X86

@[simp] theorem trunc_quad (a : Val) : Value.trunc .q a = a := by
  change a &&& 0xffffffffffffffff#64 = a
  apply BitVec.eq_of_getElem_eq
  intro i bound
  have maskBit : ∀ i : Fin 64, (0xffffffffffffffff#64).getLsbD i.val = true := by
    decide +revert +kernel
  have constant : (0xffffffffffffffff#64)[i] = true := by
    simpa only [BitVec.getLsbD_eq_getElem (h := bound)] using maskBit ⟨i, bound⟩
  simp only [BitVec.getElem_and, constant, Bool.and_true]

theorem imul_low (a b : Val) : (Value.imulPair .q a b).1 = a * b := by
  have signed (x : Val) : Value.sval .q x = x.toInt := by
    rw [BitVec.toInt_eq_msb_cond]
    have sign : x[63] = x.getMsbD 0 := by simp [BitVec.getMsbD, BitVec.getLsbD_eq_getElem]
    simp [Value.sval, Value.uval, Value.msb, Size.signBit, Size.bits, BitVec.msb, sign]
  simp only [Value.imulPair, signed]
  have low (n : Int) : BitVec.ofNat 64 ((n % (2 ^ 128)).toNat % (2 ^ 64)) = BitVec.ofInt 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_ofInt]
    omega
  change BitVec.ofNat 64 (((a.toInt * b.toInt) % (2 ^ 128)).toNat % (2 ^ 64)) = _
  rw [low, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

def multiplied (s : Cpu) (dst : GPR) (x y : Val) (width : Nat) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let updated := s₄.setFlags (Flags.mulFlags (Value.imulOverflow .q x y) sf zf af pf s.flags)
  (updated.setReg .q dst (x * y)).setRip (s.rip + BitVec.ofNat 64 width)

@[simp] theorem mul_register (s : Cpu) (dst src : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.imulr .q dst (.reg src) none, width⟩ s =
      multiplied s dst (s.regs.get dst) (s.regs.get src) width := by
  simp [step, multiplied, Cpu.stopped, Op.lockIllegal, running,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg, imul_low]

@[simp] theorem mul_immediate (s : Cpu) (dst src : GPR) (value : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.imulr .q dst (.reg src) (some value), width⟩ s =
      multiplied s dst (s.regs.get src) value width := by
  simp [step, multiplied, Cpu.stopped, Op.lockIllegal, running,
    show imulrEncodable .q = true by decide, Cpu.readOperand, Cpu.getReg, imul_low]

def testZero (s : Cpu) (r : GPR) (width : Nat) : Cpu :=
  let (af, rest) := s.undefBit
  (rest.setFlags (Flags.logic .q (s.regs.get r) af s.flags)).setRip (s.rip + BitVec.ofNat 64 width)

@[simp] theorem test_zero (s : Cpu) (r : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .test .q (.reg r) (.reg r), width⟩ s = testZero s r width := by
  simp [step, testZero, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

def compare (s : Cpu) (r : GPR) (value : Val) (width : Nat) : Cpu :=
  (s.setFlags (Flags.sub .q (s.regs.get r) value s.flags)).setRip (s.rip + BitVec.ofNat 64 width)

@[simp] theorem compare_immediate (s : Cpu) (r : GPR) (value : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.imm value), width⟩ s = compare s r value width := by
  simp [step, compare, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

@[simp] theorem condition_above (f : Flags) (a b : Val) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have sub_eq (x y : BitVec 64) : (x - y == 0#64) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, trunc_quad,
    Value.isZero, Flags.subResult]
  change (!decide (a.toNat < b.toNat) && !((a : BitVec 64) - b == 0#64)) = _
  rw [sub_eq a b]
  by_cases h : a = b
  · simp [h]
  · have ne : a.toNat ≠ b.toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
    apply Bool.eq_iff_iff.mpr
    simp [h]
    omega

@[simp] theorem condition_below (f : Flags) (a b : Val) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval]

@[simp] theorem condition_zero (s : Cpu) (r : GPR) (w : Nat) :
    Cc.eval .e (testZero s r w).flags = (s.regs.get r == 0) := by
  simp [Cc.eval, testZero, Flags.logic, Flags.fromResult, Value.isZero]

@[simp] theorem conditional_branch (s : Cpu) (cond : Cc) (disp : Val) (width : Nat)
    (running : s.ms = none) :
    step ⟨.jcc cond disp, width⟩ s =
      if cond.eval s.flags then s.setRipChecked (s.rip + BitVec.ofNat 64 width + disp)
      else s.setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running]

@[simp] theorem checked_branch (s : Cpu) (dest : Val) (ok : canonical dest = true) :
    s.setRipChecked dest = s.setRip dest := by
  simp [Cpu.setRipChecked, Cpu.setRip, ok]

@[simp] theorem compare_flags (s : Cpu) (r : GPR) (value : Val) (width : Nat) :
    (compare s r value width).flags = Flags.sub .q (s.regs.get r) value s.flags := rfl

@[simp] theorem mov_reg (s : Cpu) (dst src : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.reg src), width⟩ s =
      (s.setReg .q dst (s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg]

@[simp] theorem mov_imm (s : Cpu) (sz : Size) (dst : GPR) (v : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.mov sz (.reg dst) (.imm v), width⟩ s =
      (s.setReg sz dst (Value.trunc sz v)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand]

@[simp] theorem add_reg (s : Cpu) (dst src : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.reg src), width⟩ s =
      ((s.setFlags (Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags)).setReg .q dst
        (s.regs.get dst + s.regs.get src)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.addResult]

@[simp] theorem add_imm (s : Cpu) (dst : GPR) (v : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.imm v), width⟩ s =
      ((s.setFlags (Flags.add .q (s.regs.get dst) v s.flags)).setReg .q dst
        (s.regs.get dst + v)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.addResult]

@[simp] theorem and_imm (s : Cpu) (dst : GPR) (v : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .and .q (.reg dst) (.imm v), width⟩ s =
      let out := s.regs.get dst &&& v
      ((s.undefBit.2.setFlags (Flags.logic .q out s.undefBit.1 s.flags)).setReg .q dst out).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg]

@[simp] theorem zero_reg32 (s : Cpu) (r : GPR) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), width⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d r 0).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Value.trunc]


@[simp] theorem mov_load (s : Cpu) (dst base : GPR) (disp : Val) (width : Nat)
    (running : s.ms = none) :
    step ⟨.mov .q (.reg dst) (.mem {base := some base, disp}), width⟩ s =
      (s.setReg .q dst (s.mem.readSize .q (s.regs.get base + disp))).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]

@[simp] theorem mov_store (s : Cpu) (src base : GPR) (disp : Val) (width : Nat)
    (running : s.ms = none) :
    step ⟨.mov .q (.mem {base := some base, disp}) (.reg src), width⟩ s =
      ({ s with mem := s.mem.writeSize .q (s.regs.get base + disp) (s.regs.get src) }).setRip
        (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset]

@[simp] theorem lea_disp (s : Cpu) (dst base : GPR) (disp : Val) (width : Nat)
    (running : s.ms = none) :
    step ⟨.lea .q dst {base := some base, disp}, width⟩ s =
      (s.setReg .q dst (s.regs.get base + disp)).setRip (s.rip + BitVec.ofNat 64 width) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Ea.offset]

@[simp] theorem return_step (s : Cpu) (running : s.ms = none)
    (canonicalRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step ⟨.ret, 1⟩ s =
      (s.setReg .q .rsp (s.regs.get .rsp + 8)).setRip (s.mem.readSize .q (s.regs.get .rsp)) := by
  change canonical (s.mem.readSize .q s.regs.rsp) = true at canonicalRet
  simp [step, Cpu.stopped, Op.lockIllegal, running, canonicalRet, Cpu.readMem, Regs.get, Cpu.setRip]

end Libp2p.ShellLayout.X86_64
