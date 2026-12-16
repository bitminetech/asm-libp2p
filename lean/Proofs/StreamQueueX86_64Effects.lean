import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamQueueX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamQueue.X86_64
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

def effect (i : Fin 41) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 56 s.flags)).setReg .q .rsp (p - 56)).setRip (s.rip + 4)
  | 1 => load s .rax (s.regs.rsi+8) 4
  | 2 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 3 => branch s .e 118
  | 4 => store s (p+32) s.regs.rdi 5
  | 5 => store s (p+40) s.regs.rsi 5
  | 6 => store s (p+48) s.regs.rdx 5
  | 7 => callEffect (-305) s
  | 8 => load s .rdi (p+32) 5
  | 9 => load s .rsi (p+40) 5
  | 10 => load s .rdx (p+48) 5
  | 11 => load s .r8 s.regs.rsi 3
  | 12 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 13 => branch s .e 82
  | 14 => load s .r9 (s.regs.rsi+16) 4
  | 15 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 16 => load s .r10 (s.regs.rsi+8) 4
  | 17 => load s .r11 (s.regs.r9+96) 4
  | 18 => load s .rax (s.regs.r9+104) 4
  | 19 => (s.setFlags (Flags.sub .q s.regs.r11 (-1) s.flags)).setRip (s.rip+4)
  | 20 => branch s .ne 6
  | 21 => store s (s.regs.r9+88) s.regs.r8 4
  | 22 => s.setRipChecked (s.rip+2+6)
  | 23 => plus s .r11 s.regs.r11 s.regs.rdi 3
  | 24 => store s s.regs.r11 s.regs.r8 3
  | 25 => store s (s.regs.r9+96) s.regs.r8 4
  | 26 => plus s .rax s.regs.rax s.regs.r10 3
  | 27 => store s (s.regs.r9+104) s.regs.rax 4
  | 28 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 29 => plus s .r8 s.regs.r8 24 4
  | 30 => (s.setReg .d .rax ((s.mem.read s.regs.rdx).setWidth 64)).setRip (s.rip+3)
  | 31 => ({s with mem := s.mem.write s.regs.r8 (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+3)
  | 32 => plus s .rdx s.regs.rdx 1 4
  | 33 => plus s .r8 s.regs.r8 1 4
  | 34 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 35 => branch s .ne (-20)
  | 36 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 37 => s.setRipChecked (s.rip+2+5)
  | 38 => (s.setReg .d .rax 1).setRip (s.rip+5)
  | 39 => plus s .rsp p 56 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_stream_queue_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.StreamQueue.X86_64
