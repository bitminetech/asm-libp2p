import Requirements.QStreamBindX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.QStreamBind.X86_64
open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store return_step conditional_branch checked_branch)

set_option linter.unusedSimpArgs false

def lowWord (x : Val) : Val := (x.setWidth 32).setWidth 64
def handleOperand (s : Cpu) : Val := s.regs.rdi + s.regs.rax + 16
def mapOperand (s : Cpu) : Val := s.regs.rdx + s.regs.rcx * 4

def shifted (s : Cpu) : Cpu :=
  let v := s.regs.rax
  let next := v >>> (4 : Nat)
  let (cf, taken1) := s.undefBit
  let (overflow, taken2) := taken1.undefBit
  let (af, taken3) := taken2.undefBit
  ((taken3.setFlags (Flags.shiftFlags .shr .q v next 4 cf overflow af s.flags)).setReg .q .rax next)
    |>.setRip (s.rip + 4)

def multiplied (s : Cpu) : Cpu :=
  let a := Value.trunc .d s.regs.rax
  let factor : Val := 0xe9bd37a7
  let (sf, s1) := s.undefBit
  let (zf, s2) := s1.undefBit
  let (af, s3) := s2.undefBit
  let (pf, s4) := s3.undefBit
  ((s4.setFlags (Flags.mulFlags (Value.imulOverflow .d a factor) sf zf af pf s.flags)).setReg .d .rax
    (Value.imulPair .d a factor).1).setRip (s.rip + 6)

def effect (i : Fin 14) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rcx (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3)
  | 1 => (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsi + 8))).setRip (s.rip + 4)
  | 2 => ({s with mem := s.mem.writeSize .q (handleOperand s) s.regs.rcx} : Cpu).setRip (s.rip + 5)
  | 3 => (s.setReg .d .rcx (Value.trunc .d s.regs.rcx)).setRip (s.rip + 2)
  | 4 => (s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rdi + 1320)) s.flags)).setRip (s.rip + 7)
  | 5 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2 + 30) else s.setRip (s.rip + 2)
  | 6 =>
      let amount := s.mem.readSize .q (s.regs.rdi + 1312)
      ((s.setFlags (Flags.sub .q s.regs.rax amount s.flags)).setReg .q .rax (s.regs.rax - amount)).setRip (s.rip + 7)
  | 7 => shifted s
  | 8 => multiplied s
  | 9 => (s.setReg .q .rdx (s.mem.readSize .q (s.regs.rdi + 1488))).setRip (s.rip + 7)
  | 10 =>
      ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx (s.regs.rdx + s.regs.rdi)).setRip (s.rip + 3)
  | 11 => ({s with mem := s.mem.writeSize .d (mapOperand s) (Value.trunc .d s.regs.rax)} : Cpu).setRip (s.rip + 3)
  | 12 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxHeartbeats 3500000 in
theorem instruction_effect (i : Fin 14) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 13 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .d = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      multiplied, effect, shifted, handleOperand, mapOperand, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.sar, Value.trunc, Flags.shiftCount, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal]
  · simp [returning rfl, Cpu.setRip, Cpu.setReg, running]
end Libp2p.QStreamBind.X86_64

namespace Libp2p.QStreamBind.X86_64
open X86

theorem lowWord_trunc (v : Val) : Value.trunc .d v = lowWord v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [Value.trunc_getLsbD]
  simp [Size.bits, lowWord, BitVec.getLsbD_setWidth, inside, Bool.and_comm]
  rfl

private theorem asSigned32 (x : Val) : Value.sval .d x = (x.setWidth 32).toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  unfold Value.sval Value.uval Value.msb
  change (if x.getLsbD 31 then _ else _) = _
  simp [lowWord_trunc, lowWord, BitVec.msb, BitVec.getMsbD, Size.bits]
  split <;> omega

theorem imul32_low (a b : Val) :
    (Value.imulPair .d a b).1 =
      ((a.setWidth 32 * b.setWidth 32 : BitVec 32)).setWidth 64 := by
  simp only [Value.imulPair, asSigned32]
  have low (n : Int) : BitVec.ofNat 64 ((n % (2 ^ 64)).toNat % (2 ^ 32)) =
      (BitVec.ofInt 32 n).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    omega
  change BitVec.ofNat 64 ((((a.setWidth 32).toInt * (b.setWidth 32).toInt) % 2^64).toNat % 2^32) = _
  rw [low, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem multiplied_value (s : Cpu) :
    (multiplied s).regs.rax =
      ((s.regs.rax.setWidth 32 * 0xe9bd37a7#32 : BitVec 32)).setWidth 64 := by
  simp only [multiplied, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get,
    Regs.set, imul32_low, Value.writeView, lowWord_trunc, lowWord, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq]
  rfl

end Libp2p.QStreamBind.X86_64
