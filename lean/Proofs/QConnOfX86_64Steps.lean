import Requirements.QConnOfX86_64
import Proofs.ShellSizeX86_64Steps
import X86.Theorems

namespace Libp2p.QConnOf.X86_64
open X86

set_option linter.unusedSimpArgs false

def mapOperand (s : Cpu) : Val := s.regs.rcx + s.regs.r8 * 4

def multiplied (s : Cpu) : Cpu :=
  let a := s.regs.rax
  let factor : Val := 1680
  let (sf, s1) := s.undefBit
  let (zf, s2) := s1.undefBit
  let (af, s3) := s2.undefBit
  let (pf, s4) := s3.undefBit
  ((s4.setFlags (Flags.mulFlags (Value.imulOverflow .q a factor) sf zf af pf s.flags)).setReg .q .rax
    (Value.imulPair .q a factor).1).setRip (s.rip + 7)

def cleared (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def effect (i : Fin 23) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rsi (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3)
  | 1 => (s.setReg .d .r8 (Value.trunc .d s.regs.rsi)).setRip (s.rip + 3)
  | 2 => (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rdi + 1304))).setRip (s.rip + 7)
  | 3 => (s.setFlags (Flags.sub .q s.regs.r8 s.regs.r9 s.flags)).setRip (s.rip + 3)
  | 4 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2 + 63) else s.setRip (s.rip + 2)
  | 5 => (s.setReg .q .rcx (s.mem.readSize .q (s.regs.rdi + 1496))).setRip (s.rip + 7)
  | 6 =>
      ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx
        (s.regs.rcx + s.regs.rdi)).setRip (s.rip + 3)
  | 7 => (s.setReg .d .rax (s.mem.readSize .d (mapOperand s))).setRip (s.rip + 4)
  | 8 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.r9 s.flags)).setRip (s.rip + 3)
  | 9 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2 + 44) else s.setRip (s.rip + 2)
  | 10 => multiplied s
  | 11 =>
      let start := s.mem.readSize .q (s.regs.rdi + 1296)
      ((s.setFlags (Flags.add .q s.regs.rax start s.flags)).setReg .q .rax
        (s.regs.rax + start)).setRip (s.rip + 7)
  | 12 => (s.setReg .q .r10 (s.regs.rdi + s.regs.rax)).setRip (s.rip + 4)
  | 13 => (s.setFlags (Flags.sub .d (s.mem.readSize .d (s.regs.r10 + 4)) 0 s.flags)).setRip (s.rip + 5)
  | 14 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 19) else s.setRip (s.rip + 2)
  | 15 =>
      let flags := s.mem.readSize .q (s.regs.r10 + 8)
      (s.undefBit.2.setFlags (Flags.logic .q (flags &&& 1024#64) s.undefBit.1 s.flags)).setRip (s.rip + 8)
  | 16 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 9) else s.setRip (s.rip + 2)
  | 17 => (s.setFlags (Flags.sub .q s.regs.rsi (s.mem.readSize .q (s.regs.r10 + 1664)) s.flags)).setRip (s.rip + 7)
  | 18 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 2) else s.setRip (s.rip + 2)
  | 19 => cleared s
  | 20 => ({s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 21 => cleared s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option maxHeartbeats 6000000 in
theorem instruction_effect (i : Fin 23) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 22 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨
      i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, multiplied, cleared, mapOperand, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal]
  · simp [returning rfl, Cpu.setRip, Cpu.setReg, running]

end Libp2p.QConnOf.X86_64
