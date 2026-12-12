import Models.McSentX86_64
import Proofs.PeerOtherX86_64Steps

namespace Libp2p.McSent.X86_64
open X86
open Libp2p.PeerOther.X86_64 (load cmp branch zero)

def slotOf (s : Cpu) : Val := s.regs.rdi + s.regs.rdx * 8#64 + 80#64

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a >>> n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shr .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def mask (s : Cpu) (reg : GPR) (value : Val) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .q value af s.flags)).setReg .q reg value).setRip (s.rip + 4)

def shiftFromCL (s : Cpu) : Nat := Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)

def stepEffect (s : Cpu) : Nat → Cpu
  | 0 => load s .rcx s.regs.rsi 3
  | 1 => load s .r10 (s.regs.rsi + 8) 4
  | 2 => (s.setReg .q .rsi s.regs.rdx).setRip (s.rip + 3)
  | 3 => (s.setReg .q .rdx s.regs.rcx).setRip (s.rip + 3)
  | 4 => shiftRight s .rdx s.regs.rdx 5 4
  | 5 => mask s .rcx (s.regs.rcx &&& 31)
  | 6 => shiftLeft s .rcx s.regs.rcx 1 3
  | 7 => load s .r8 (slotOf s) 5
  | 8 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip + 3)
  | 9 => shiftRight s .r9 s.regs.r9 (shiftFromCL s) 3
  | 10 => mask s .r9 (s.regs.r9 &&& 3)
  | 11 => (s.setReg .d .r11 3).setRip (s.rip + 6)
  | 12 => cmp s .q s.regs.r10 s.regs.r11 3
  | 13 => (s.setReg .q .r10 (if Cc.eval .ae s.flags then s.regs.r11 else s.regs.r10)).setRip (s.rip + 4)
  | 14 => zero s
  | 15 => cmp s .q s.regs.r9 s.regs.r10 3
  | 16 => branch s .ae 21
  | 17 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | 18 => shiftLeft s .rax s.regs.rax (shiftFromCL s) 3
  | 19 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.rax s.flags)).setReg .q .r8
      (s.regs.r8 + s.regs.rax)).setRip (s.rip + 3)
  | 20 => ({s with mem := s.mem.writeSize .q (slotOf s) s.regs.r8} : Cpu).setRip (s.rip + 5)
  | 21 => (s.setReg .d .rax 1).setRip (s.rip + 5)
  | 22 => ({s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 23 => zero s
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000 in
theorem instruction_effect (i : Fin 25) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = stepEffect s i.val := by
  obtain ⟨i, bound⟩ := i
  have sitesBound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases sitesBound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset,
      Regs.get, stepEffect, instructions, sites, slot, slotOf, load, cmp, branch, zero, shiftRight,
      shiftLeft, shiftFromCL, mask, Value.trunc, Size.mask, BitVec.and_allOnes,
      wordMask, Flags.shiftCount, Flags.subResult, Flags.addResult, Scale.toVal, returning, BitVec.add_assoc]
  all_goals
    first
    | split <;> simp_all
    | simp [Cpu.setRip, Cpu.setReg, running]

end Libp2p.McSent.X86_64
