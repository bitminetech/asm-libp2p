import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.StreamMsProtoX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.StreamMsProto.X86_64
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

def effect (i : Fin 24) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 216 s.flags)).setReg .q .rsp (p - 216)).setRip (s.rip + 7)
  | 1 | 6 => load s .rax s.regs.rsi 3
  | 2 => store s (p+32) s.regs.rdi 5
  | 3 => store s (p+40) s.regs.rax 5
  | 4 => load s .rsi (s.regs.rsi+8) 4
  | 5 => plus s .rsi s.regs.rsi s.regs.rdi 3
  | 7 => store s (p+48) s.regs.rax 5
  | 8 => store s (p+56) 0 9
  | 9 => plus s .rsi s.regs.rsi 8 4
  | 10 => (s.setReg .q .rdi (p+48)).setRip (s.rip+5)
  | 11 => (s.setReg .q .rdx (p+64)).setRip (s.rip+5)
  | 12 => callEffect (-9855) s
  | 13 => load s .rdi (p+32) 5
  | 14 => load s .rax (p+40) 5
  | 15 => load s .rcx (p+64) 5
  | 16 => store s (p+48) 0 9
  | 17 => store s (p+56) s.regs.rcx 5
  | 18 => store s (p+64) s.regs.rax 5
  | 19 => (s.setReg .q .rsi (p+48)).setRip (s.rip+5)
  | 20 => (s.setReg .q .rdx (p+72)).setRip (s.rip+5)
  | 21 => callEffect 72784 s
  | 22 => plus s .rsp p 216 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_stream_ms_proto_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.StreamMsProto.X86_64
