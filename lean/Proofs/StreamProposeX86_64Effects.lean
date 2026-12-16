import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamProposeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamPropose.X86_64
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

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def effect (i : Fin 26) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 72 s.flags)).setReg .q .rsp (p - 72)).setRip (s.rip + 4)
  | 1 => load s .rax s.regs.rsi 3
  | 2 => store s (p+32) s.regs.rdi 5
  | 3 => store s (p+40) s.regs.rax 5
  | 4 => plus s .rax s.regs.rax s.regs.rdi 3
  | 5 => load s .rcx (s.regs.rax+288) 7
  | 6 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 7 => branch s .ne 55
  | 8 => (s.setReg .q .rsi (s.regs.rax+304)).setRip (s.rip+7)
  | 9 => (s.setReg .q .rdi (s.regs.rdi+520)).setRip (s.rip+7)
  | 10 => (s.setReg .q .rdx (p+56)).setRip (s.rip+5)
  | 11 => callEffect (-936) s
  | 12 => load s .rdi (p+32) 5
  | 13 => store s (p+48) 15 9
  | 14 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 15 => (s.setReg .q .rdx (p+56)).setRip (s.rip+5)
  | 16 => callEffect (-613) s
  | 17 => s.setRipChecked (s.rip+2+32)
  | 18 => load s .rdx (s.regs.rax+304) 7
  | 19 => ShellSize.X86_64.multiplied s .rdx s.regs.rdx 136 7
  | 20 => plus s .rcx s.regs.rcx s.regs.rdx 3
  | 21 => store s (p+48) s.regs.rcx 5
  | 22 => (s.setReg .q .rsi (p+40)).setRip (s.rip+5)
  | 23 => callEffect (-519) s
  | 24 => plus s .rsp p 72 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_stream_propose_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.StreamPropose.X86_64
