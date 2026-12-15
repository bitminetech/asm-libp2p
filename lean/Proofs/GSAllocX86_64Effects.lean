import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.GSAllocX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.GSAlloc.X86_64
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

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def effectWith (grow seek split : Val) (i : Fin 67) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => (s.setReg .q .rdx s.regs.rsi).setRip (s.rip+3)
  | 1 => load s .rsi (s.regs.rsi + 8) 4
  | 2 => (s.setReg .d .rcx (6)).setRip (s.rip+5)
  | 3 => (s.setReg .d .r8 (64)).setRip (s.rip+6)
  | 4 => (s.setReg .q .r9 (s.regs.rdi+1640)).setRip (s.rip+7)
  | 5 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rdi + 1472)) 7
  | 6 => if Cc.eval .a s.flags then s.setRipChecked (s.rip + 6 + 222) else s.setRip (s.rip + 6)
  | 7 => (s.setReg .q .rax s.regs.r8).setRip (s.rip+3)
  | 8 => ((s.setFlags (Flags.sub .q s.regs.rax (40) s.flags)).setReg .q .rax (s.regs.rax - (40))).setRip (s.rip+4)
  | 9 => cmp s .q s.regs.rax s.regs.rsi 3
  | 10 => if Cc.eval .ae s.flags then s.setRipChecked (s.rip + 2 + 12) else s.setRip (s.rip + 2)
  | 11 => ((s.setFlags (Flags.inc .q s.regs.rcx  s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip+3)
  | 12 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.r8)).setRip (s.rip+3)
  | 13 => ((s.setFlags (Flags.add .q s.regs.r9 (8) s.flags)).setReg .q .r9 (s.regs.r9 + (8))).setRip (s.rip+4)
  | 14 => s.setRipChecked (s.rip+2+grow)
  | 15 => (s.setReg .q .rsi s.regs.r8).setRip (s.rip+3)
  | 16 => load s .r10 (s.regs.r9) 3
  | 17 => cmp s .q s.regs.r10 (-1) 4
  | 18 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip + 2 + 25) else s.setRip (s.rip + 2)
  | 19 => cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rdi + 1472)) 7
  | 20 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 6 + 173) else s.setRip (s.rip + 6)
  | 21 => ((s.setFlags (Flags.inc .q s.regs.rcx  s.flags)).setReg .q .rcx (s.regs.rcx + 1)).setRip (s.rip+3)
  | 22 => ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r8 s.flags)).setReg .q .r8 (s.regs.r8 + s.regs.r8)).setRip (s.rip+3)
  | 23 => ((s.setFlags (Flags.add .q s.regs.r9 (8) s.flags)).setReg .q .r9 (s.regs.r9 + (8))).setRip (s.rip+4)
  | 24 => s.setRipChecked (s.rip+2+seek)
  | 25 => load s .r11 (s.regs.rdi + 1464) 7
  | 26 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.r10 s.flags)).setReg .q .r11 (s.regs.r11 + s.regs.r10)).setRip (s.rip+3)
  | 27 => (s.setReg .q .rax s.regs.r11).setRip (s.rip+3)
  | 28 => ((s.setFlags (Flags.add .q s.regs.rax (16) s.flags)).setReg .q .rax (s.regs.rax + (16))).setRip (s.rip+4)
  | 29 => store s (s.regs.rdx) s.regs.rax 3
  | 30 => ((s.setFlags (Flags.add .q s.regs.r11 s.regs.rdi s.flags)).setReg .q .r11 (s.regs.r11 + s.regs.rdi)).setRip (s.rip+3)
  | 31 => load s .rax (s.regs.r11 + 8) 4
  | 32 => store s (s.regs.r9) s.regs.rax 3
  | 33 => cmp s .q s.regs.rax (-1) 4
  | 34 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 14) else s.setRip (s.rip + 2)
  | 35 => ((s.setFlags (Flags.sub .q s.regs.rax s.regs.r10 s.flags)).setReg .q .rax (s.regs.rax - s.regs.r10)).setRip (s.rip+3)
  | 36 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r11 s.flags)).setReg .q .rax (s.regs.rax + s.regs.r11)).setRip (s.rip+3)
  | 37 => store s (s.regs.rax + 16) (-1) 8
  | 38 => load s .rax (s.regs.rdx + 8) 4
  | 39 => store s (s.regs.r11 + 16) (-1) 8
  | 40 => store s (s.regs.r11 + 24) s.regs.rax 4
  | 41 => store s (s.regs.r11 + 32) (0) 8
  | 42 => cmp s .q s.regs.r8 s.regs.rsi 3
  | 43 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 59) else s.setRip (s.rip + 2)
  | 44 => ((s.setFlags (Flags.dec .q s.regs.rcx  s.flags)).setReg .q .rcx (s.regs.rcx - 1)).setRip (s.rip+3)
  | 45 => shiftRight s .r8 s.regs.r8 1 3
  | 46 => ((s.setFlags (Flags.sub .q s.regs.r9 (8) s.flags)).setReg .q .r9 (s.regs.r9 - (8))).setRip (s.rip+4)
  | 47 => (s.setReg .q .rax s.regs.r10).setRip (s.rip+3)
  | 48 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax (s.regs.rax + s.regs.r8)).setRip (s.rip+3)
  | 49 => store s (s.regs.r9) s.regs.rax 3
  | 50 => (s.setReg .q .rax s.regs.r11).setRip (s.rip+3)
  | 51 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax (s.regs.rax + s.regs.r8)).setRip (s.rip+3)
  | 52 => (s.setReg .q .rdx (4294967296)).setRip (s.rip+10)
  | 53 => ((s.setFlags (Flags.add .q s.regs.rdx s.regs.rcx s.flags)).setReg .q .rdx (s.regs.rdx + s.regs.rcx)).setRip (s.rip+3)
  | 54 => store s (s.regs.rax) s.regs.rdx 3
  | 55 => store s (s.regs.rax + 8) (-1) 8
  | 56 => store s (s.regs.rax + 16) (-1) 8
  | 57 => s.setRipChecked (s.rip+2+split)
  | 58 => store s (s.regs.r11) s.regs.rcx 3
  | 59 => load s .rax (s.regs.rdi + 1976) 7
  | 60 => ((s.setFlags (Flags.add .q s.regs.rax s.regs.r8 s.flags)).setReg .q .rax (s.regs.rax + s.regs.r8)).setRip (s.rip+3)
  | 61 => store s (s.regs.rdi + 1976) s.regs.rax 7
  | 62 => zero s .rax 2
  | 63 => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)
  | 64 => store s (s.regs.rdx) (0) 7
  | 65 => zero s .rax 2
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

def effect := effectWith (-37) (-34) (-64)

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_gs_alloc_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect, effectWith, store, load, VarintPut.X86_64.write_byte, shiftLeft, BitVec.and_self, branch, zero, cmp, shiftRight, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.GSAlloc.X86_64
