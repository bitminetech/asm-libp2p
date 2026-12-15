import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.McDropTailX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.McDropTail.X86_64
open X86
set_option linter.unusedSimpArgs false

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def branch (s : Cpu) (cc : Cc) (delta : Val) : Cpu :=
  if cc.eval s.flags then s.setRipChecked (s.rip + 2#64 + delta) else s.setRip (s.rip + 2#64)

def effect (i : Fin 21) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 56 s.flags)).setReg .q .rsp (p - 56)).setRip (s.rip + 4)
  | 1 | 11 => load s .rax (s.regs.rdi+1552) 7
  | 2 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 3 => branch s .e 81
  | 4 => store s (p+32) s.regs.rdi 5
  | 5 => store s (p+40) s.regs.rsi 5
  | 6 => callEffect (-50847) s
  | 7 => load s .rdi (p+32) 5
  | 8 => load s .rsi (p+40) 5
  | 9 => load s .rdx (s.regs.rsi+32) 4
  | 10 => store s (s.regs.rdi+s.regs.rdx+72) 0 9
  | 12 => ((s.setFlags (Flags.dec .q s.regs.rax s.flags)).setReg .q .rax (s.regs.rax - 1)).setRip (s.rip+3)
  | 13 => store s (s.regs.rdi+1552) s.regs.rax 7
  | 14 => load s .rdx (s.regs.rdi+1392) 7
  | 15 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rdi s.flags)).setReg .q .rdx
      (s.regs.rdx+s.regs.rdi)).setRip (s.rip+3)
  | 16 =>
    let v := s.mem.readSize .q (s.regs.rdi+1408)
    ((s.setFlags (Flags.add .q s.regs.rdi v s.flags)).setReg .q .rdi (s.regs.rdi+v)).setRip (s.rip+7)
  | 17 => ((s.setFlags (Flags.add .q s.regs.rsi 8 s.flags)).setReg .q .rsi (s.regs.rsi+8)).setRip (s.rip+4)
  | 18 => callEffect (-1841) s
  | 19 => ((s.setFlags (Flags.add .q p 56 s.flags)).setReg .q .rsp (p + 56)).setRip (s.rip+4)
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_mc_drop_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.McDropTail.X86_64
