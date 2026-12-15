import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.PBBytesX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.PBBytes.X86_64
open X86
set_option linter.unusedSimpArgs false

def load (s : Cpu) (target : GPR) (address : Val) (len : Nat) : Cpu :=
  (s.setReg .q target (s.mem.readSize .q address)).setRip (s.rip + BitVec.ofNat 64 len)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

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

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def effectWith (back again : Val) (i : Fin 40) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.add .q s.regs.rsi (s.mem.readSize .q (s.regs.rdi+16)) s.flags)).setReg .q .rsi
      (s.regs.rsi + s.mem.readSize .q (s.regs.rdi+16))).setRip (s.rip+4)
  | 1 => ((s.setFlags (Flags.add .q s.regs.rdx (s.mem.readSize .q (s.regs.rdi+24)) s.flags)).setReg .q .rdx
      (s.regs.rdx + s.mem.readSize .q (s.regs.rdi+24))).setRip (s.rip+4)
  | 2 => (s.setReg .q .r8 s.regs.rdx).setRip (s.rip+3)
  | 3 => load s .rax s.regs.rdi 3
  | 4 => shiftLeft s .rax s.regs.rax 3 4
  | 5 => ((s.setFlags (Flags.add .q s.regs.rax 2 s.flags)).setReg .q .rax (s.regs.rax+2)).setRip (s.rip+4)
  | 6 | 17 => cmp s .q s.regs.rax 128 6
  | 7 | 18 => branch s .b 22
  | 8 | 19 => (s.setReg .q .r9 s.regs.rax).setRip (s.rip+3)
  | 9 | 20 =>
    let v := s.regs.r9 ||| 128
    ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .r9 v).setRip (s.rip+7)
  | 10 | 21 | 31 => ({s with mem := s.mem.write s.regs.r8 (s.regs.r9.truncate 8)} : Cpu).setRip (s.rip+3)
  | 11 | 15 | 22 | 26 | 33 => ((s.setFlags (Flags.inc .q s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+3)
  | 12 | 23 => shiftRight s .rax s.regs.rax 7 4
  | 13 | 24 => s.setRipChecked (s.rip+2+back)
  | 14 | 25 => ({s with mem := s.mem.write s.regs.r8 (s.regs.rax.truncate 8)} : Cpu).setRip (s.rip+3)
  | 16 | 27 => load s .rax (s.regs.rdi+8) 4
  | 28 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 29 => branch s .e 18
  | 30 => (s.setReg .d .r9 ((s.mem.read s.regs.rsi).setWidth 64)).setRip (s.rip+4)
  | 32 => ((s.setFlags (Flags.inc .q s.regs.rsi s.flags)).setReg .q .rsi (s.regs.rsi+1)).setRip (s.rip+3)
  | 34 => ((s.setFlags (Flags.dec .q s.regs.rax s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+3)
  | 35 => s.setRipChecked (s.rip+2+again)
  | 36 => ((s.setFlags (Flags.sub .q s.regs.r8 s.regs.rdx s.flags)).setReg .q .r8 (s.regs.r8-s.regs.rdx)).setRip (s.rip+3)
  | 37 => ({s with mem := s.mem.writeSize .q s.regs.rcx s.regs.r8} : Cpu).setRip (s.rip+3)
  | 38 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

def effect := effectWith (-30) (-23)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_pb_bytes_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, effectWith, load, VarintPut.X86_64.write_byte, shiftLeft, BitVec.and_self, branch, zero, cmp, shiftRight, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.PBBytes.X86_64
