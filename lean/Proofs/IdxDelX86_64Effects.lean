import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.IdxDelX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.IdxDel.X86_64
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

def effectWith (j15 j43 j50 j58 : Val) (i : Fin 64) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .r8 (s.mem.readSize .q (s.regs.rsi))).setRip (s.rip+3)
  | 1 => (s.setReg .q .r9 (s.mem.readSize .q (s.regs.rsi + 0x8))).setRip (s.rip+4)
  | 2 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 0x10)) 5
  | 3 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rdx s.flags)).setReg .q .r9 (s.regs.r9 + s.regs.rdx)).setRip (s.rip+3)
  | 4 => (s.setReg .q .r10 (s.mem.readSize .q (s.regs.r9))).setRip (s.rip+3)
  | 5 => ((s.setFlags (Flags.add .q s.regs.r9 0x8 s.flags)).setReg .q .r9 (s.regs.r9 + 0x8)).setRip (s.rip+4)
  | 6 => (s.setReg .q .rax 0xcbf29ce484222325).setRip (s.rip+10)
  | 7 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r10 s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 8 => branch s .e (29#64)
  | 9 => (s.setReg .d .r11 (Value.zext .b (s.mem.readSize .b s.regs.r9))).setRip (s.rip+4)
  | 10 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rax ^^^ s.regs.r11) s.undefBit.1 s.flags)).setReg .q .rax (s.regs.rax ^^^ s.regs.r11)).setRip (s.rip + 3)
  | 11 => (s.setReg .q .r11 0x100000001b3).setRip (s.rip+10)
  | 12 => ShellSize.X86_64.multiplied s .rax s.regs.rax s.regs.r11 4
  | 13 => ((s.setFlags (Flags.inc .q s.regs.r9 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip + 3)
  | 14 => ((s.setFlags (Flags.dec .q s.regs.r10 s.flags)).setReg .q .r10 (s.regs.r10 - 1)).setRip (s.rip + 3)
  | 15 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + j15)
  | 16 => zero s .r9 3
  | 17 => (s.setReg .d .r10 0x40).setRip (s.rip+6)
  | 18 => (s.setReg .q .r11 s.regs.rax).setRip (s.rip+3)
  | 19 => shiftRight s .r11 s.regs.r11 63 4
  | 20 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.rax s.flags)).setReg .q .rax (s.regs.rax + s.regs.rax)).setRip (s.rip+3)
  | 21 => (s.setReg .q .r9 (s.regs.r11+s.regs.r9*2)).setRip (s.rip+4)
  | 22 => (s.setReg .q .r11 s.regs.r9).setRip (s.rip+3)
  | 23 => ((s.setFlags (Flags.sub .q s.regs.r11 (s.mem.readSize .q (s.regs.rsi)) s.flags)).setReg .q .r11 (s.regs.r11 - (s.mem.readSize .q (s.regs.rsi)))).setRip (s.rip+3)
  | 24 => (s.setReg .q .r9 (if Cc.eval .ae s.flags then s.regs.r11 else s.regs.r9)).setRip (s.rip+4)
  | 25 => ((s.setFlags (Flags.dec .q s.regs.r10 s.flags)).setReg .q .r10 (s.regs.r10 - 1)).setRip (s.rip + 3)
  | 26 => branch s .ne (-29#64)
  | 27 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi)) 3
  | 28 => branch s .ne (41#64)
  | 29 => (s.setReg .q .rcx s.regs.r9).setRip (s.rip+3)
  | 30 => (s.setReg .d .r9 (s.mem.readSize .d (s.regs.rdi + s.regs.rcx*4))).setRip (s.rip+4)
  | 31 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.r9 s.undefBit.1 s.flags)).setRip (s.rip + 3)
  | 32 => branch s .e (68#64)
  | 33 => ((s.setFlags (Flags.dec .q s.regs.r9 s.flags)).setReg .q .r9 (s.regs.r9 - 1)).setRip (s.rip + 3)
  | 34 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi)) 3
  | 35 => branch s .ne (-122#64)
  | 36 => cmp s .q s.regs.r9 (s.mem.readSize .q (s.regs.rsi + 0x8)) 4
  | 37 => branch s .ne (3#64)
  | 38 => (s.setReg .q .r8 s.regs.rcx).setRip (s.rip+3)
  | 39 => ((s.setFlags (Flags.inc .q s.regs.rcx s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip + 3)
  | 40 => cmp s .q s.regs.rcx (s.mem.readSize .q (s.regs.rsi)) 3
  | 41 => branch s .b (-34#64)
  | 42 => zero s .rcx 2
  | 43 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + j43)
  | 44 => cmp s .q s.regs.r8 s.regs.rcx 3
  | 45 => branch s .a (12#64)
  | 46 => cmp s .q s.regs.r9 s.regs.r8 3
  | 47 => branch s .be (17#64)
  | 48 => cmp s .q s.regs.r9 s.regs.rcx 3
  | 49 => branch s .a (12#64)
  | 50 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + j50)
  | 51 => cmp s .q s.regs.r9 s.regs.r8 3
  | 52 => branch s .a (-34#64)
  | 53 => cmp s .q s.regs.r9 s.regs.rcx 3
  | 54 => branch s .be (-39#64)
  | 55 => (s.setReg .d .rax (s.mem.readSize .d (s.regs.rdi + s.regs.rcx*4))).setRip (s.rip+3)
  | 56 => ({s with mem := s.mem.writeSize .d (s.regs.rdi+s.regs.r8*4) (Value.trunc .d s.regs.rax)} : Cpu).setRip (s.rip+4)
  | 57 => (s.setReg .q .r8 s.regs.rcx).setRip (s.rip+3)
  | 58 => s.setRipChecked (s.rip + BitVec.ofNat 64 2 + j58)
  | 59 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rsi)) 3
  | 60 => branch s .e (8#64)
  | 61 => ({s with mem := s.mem.writeSize .d (s.regs.rdi+s.regs.r8*4) (Value.trunc .d 0x0)} : Cpu).setRip (s.rip+8)
  | 62 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

abbrev effect := effectWith (-34#64) (-38#64) (-29#64) (-51#64)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_delete_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, effectWith, branch, zero, cmp, shiftRight, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.IdxDel.X86_64
