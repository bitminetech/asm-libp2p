import Requirements.McTailX86_64
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.McTail.X86_64
open X86
open Libp2p.ShellSize.X86_64 (multiplied imul_low mov_load mov_store zero_reg32 return_step)

private def load (s : Cpu) (dst : GPR) (value : Val) : Cpu :=
  (s.setReg .q dst value).setRip (s.rip + 7)

private def arithmetic (s : Cpu) (dst : GPR) (rhs : Val) (subtract : Bool) (len : Val) : Cpu :=
  let lhs := s.regs.get dst
  let flags := if subtract then Flags.sub .q lhs rhs s.flags else Flags.add .q lhs rhs s.flags
  let value := if subtract then lhs - rhs else lhs + rhs
  ((s.setFlags flags).setReg .q dst value).setRip (s.rip + len)

private def andReg (s : Cpu) (dst : GPR) (rhs : Val) : Cpu :=
  let res := s.regs.get dst &&& rhs
  let (af, t) := s.undefBit
  ((t.setFlags (Flags.logic .q res af t.flags)).setReg .q dst res).setRip (s.rip + 3)

private def sarReg (s : Cpu) (dst : GPR) : Cpu :=
  let lhs := s.regs.get dst
  let res := signMask lhs
  let (cf, t) := s.undefBit
  let (overflow, t) := t.undefBit
  let (af, t) := t.undefBit
  ((t.setFlags (Flags.shiftFlags .sar .q lhs res 63 cf overflow af t.flags)).setReg .q dst res).setRip (s.rip + 4)

def effect (i : Fin 19) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rcx (usedWord s)
  | 1 => load s .rdx (headWord s)
  | 2 => load s .r8 (countWord s)
  | 3 => arithmetic s .rdx s.regs.rcx true 3
  | 4 => (s.setReg .q .rax s.regs.rdx).setRip (s.rip + 3)
  | 5 => sarReg s .rax
  | 6 => andReg s .rax s.regs.r8
  | 7 => arithmetic s .rdx s.regs.rax false 3
  | 8 => load s .rax (strideWord s)
  | 9 => multiplied s .rax s.regs.rax s.regs.rdx 4
  | 10 => arithmetic s .rax (entriesWord s) false 7
  | 11 => ((s.setFlags (Flags.neg .q s.regs.rcx s.flags)).setReg .q .rcx (-s.regs.rcx)).setRip (s.rip + 3)
  | 12 => sarReg s .rcx
  | 13 => andReg s .rax s.regs.rcx
  | 14 => andReg s .rdx s.regs.rcx
  | 15 => ({s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax} : Cpu).setRip (s.rip + 3)
  | 16 => ({s with mem := s.mem.writeSize .q (s.regs.rsi + 8) s.regs.rdx} : Cpu).setRip (s.rip + 4)
  | 17 => ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

private theorem wordMask (word : Val) : word &&& 0xffffffffffffffff#64 = word :=
  BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem instruction_effect (i : Fin 19) (s : Cpu) (running : s.ms = none)
    (returning : i.val = 18 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step instructions[i.val] s = effect i s := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp [instructions, sites, step, Cpu.stopped, running, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, imul_low,
      multiplied, effect, load, arithmetic, andReg, sarReg, signMask, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.sar, Value.trunc, Flags.shiftCount, field, entriesWord, countWord,
      headWord, usedWord, strideWord, strideField, McArgs.strideField, entriesField, capacityField, McArgs.entriesField, McArgs.capacityField,
      headField, usedField, show Size.q.mask = BitVec.allOnes 64 from rfl, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem]
  · simp [returning rfl, Cpu.setRip, Cpu.setReg, running]

end Libp2p.McTail.X86_64
