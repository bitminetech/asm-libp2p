import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.ChunkTakeX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.ChunkTake.X86_64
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

def zero (s : Cpu) (reg : GPR) (len : Nat) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af s.flags)).setReg .d reg 0).setRip (s.rip + BitVec.ofNat 64 len)

def shiftRight (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a >>> n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shr .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

def effect (i : Fin 44) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q p 8 s.flags)).setReg .q .rsp (p - 8)).setRip (s.rip + 4)
  | 1 => load s .rcx s.regs.rsi 3
  | 2 => plus s .rcx s.regs.rcx s.regs.rdi 3
  | 3 => load s .r11 (s.regs.rcx+8) 4
  | 4 => load s .r10 (s.regs.rcx+16) 4
  | 5 => ((s.setFlags (Flags.sub .q s.regs.r11 s.regs.r10 s.flags)).setReg .q .r11 (s.regs.r11-s.regs.r10)).setRip (s.rip+3)
  | 6 => load s .rax (s.regs.rsi+8) 4
  | 7 => cmp s .q s.regs.r11 s.regs.rax 3
  | 8 => branch s .b 3
  | 9 => (s.setReg .q .r11 s.regs.rax).setRip (s.rip+3)
  | 10 => load s .rax (s.regs.rsi+24) 4
  | 11 => plus s .rdx s.regs.rdx s.regs.rax 3
  | 12 => (s.setReg .q .r8 (s.regs.rcx+24)).setRip (s.rip+4)
  | 13 => plus s .r8 s.regs.r8 s.regs.r10 3
  | 14 => (s.setReg .q .rax s.regs.r11).setRip (s.rip+3)
  | 15 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 16 => branch s .e 18
  | 17 => (s.setReg .d .r9 ((s.mem.read s.regs.r8).setWidth 64)).setRip (s.rip+4)
  | 18 => ({s with mem := s.mem.write s.regs.rdx (s.regs.r9.setWidth 8)} : Cpu).setRip (s.rip+3)
  | 19 => ((s.setFlags (Flags.inc .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+3)
  | 20 => ((s.setFlags (Flags.inc .q s.regs.rdx s.flags)).setReg .q .rdx (s.regs.rdx+1)).setRip (s.rip+3)
  | 21 => ((s.setFlags (Flags.dec .q s.regs.rax s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+3)
  | 22 => s.setRipChecked (s.rip+2-23)
  | 23 => load s .r8 (s.regs.rsi+16) 4
  | 24 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 25 => load s .r9 (s.regs.r8+104) 4
  | 26 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.r11 s.flags)).setReg .q .r9 (s.regs.r9-s.regs.r11)).setRip (s.rip+3)
  | 27 => plus s .r10 s.regs.r10 s.regs.r11 3
  | 28 => load s .rax (s.regs.rcx+8) 4
  | 29 => store s (s.regs.rsi+8) s.regs.r11 4
  | 30 => store s (s.regs.rcx+16) s.regs.r10 4
  | 31 => store s (s.regs.r8+104) s.regs.r9 4
  | 32 => cmp s .q s.regs.r10 s.regs.rax 3
  | 33 => branch s .e 4
  | 34 => zero s .rax 2
  | 35 => s.setRipChecked (s.rip+2+22)
  | 36 => load s .rax s.regs.rcx 3
  | 37 => store s (s.regs.r8+88) s.regs.rax 4
  | 38 => cmp s .q s.regs.rax (-1) 4
  | 39 => branch s .ne 4
  | 40 => store s (s.regs.r8+96) s.regs.rax 4
  | 41 => callEffect (-42889) s
  | 42 => plus s .rsp p 8 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_chunk_take_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, shiftRight, cmp, zero, plus, VarintPut.X86_64.write_byte, branch, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.ChunkTake.X86_64
