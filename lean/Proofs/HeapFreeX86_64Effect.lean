import Models.HeapFreeX86_64
import Proofs.McSentX86_64Steps
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.HeapFree.X86_64
open X86
set_option linter.unusedSimpArgs false

open McSent.X86_64 (shiftLeft shiftFromCL)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def cmp (s : Cpu) (size : Size) (left right : Val) (len : Nat) : Cpu :=
  (s.setFlags (Flags.sub size left right s.flags)).setRip (s.rip + BitVec.ofNat 64 len)

def effectWith (delta : Val) (i : Fin 51) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => load s .rdx (s.regs.rsi) 3
  | 1 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 2 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 6 + 186) else s.setRip (s.rip + 6)
  | 3 => load s .rsi (s.regs.rdi + 1464) 7
  | 4 => ((s.setFlags (Flags.sub .q s.regs.rdx s.regs.rsi s.flags)).setReg .q .rdx (s.regs.rdx - s.regs.rsi)).setRip (s.rip+3)
  | 5 => ((s.setFlags (Flags.sub .q s.regs.rdx 16 s.flags)).setReg .q .rdx (s.regs.rdx - 16)).setRip (s.rip+4)
  | 6 => ((s.setFlags (Flags.add .q s.regs.rsi s.regs.rdi s.flags)).setReg .q .rsi (s.regs.rsi + s.regs.rdi)).setRip (s.rip+3)
  | 7 => load s .rcx (s.regs.rsi + s.regs.rdx) 4
  | 8 => (s.setReg .d .r10 1).setRip (s.rip+6)
  | 9 => shiftLeft s .r10 s.regs.r10 (shiftFromCL s) 3
  | 10 => let a := s.regs.rdi+1976
           let x := s.mem.readSize .q a
           store (s.setFlags (Flags.sub .q x s.regs.r10 s.flags)) a (x - s.regs.r10) 7
  | 11 => (s.setReg .q .r8 (s.regs.rdi + s.regs.rcx * 8 + 1592)).setRip (s.rip+8)
  | 12 => (s.setReg .q .r9 4294967296).setRip (s.rip+10)
  | 13 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rcx s.flags)).setReg .q .r9 (s.regs.r9 + s.regs.rcx)).setRip (s.rip+3)
  | 14 => load s .rdi (s.regs.rdi + 1472) 7
  | 15 => cmp s .q s.regs.r10 s.regs.rdi 3
  | 16 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 79) else s.setRip (s.rip + 2)
  | 17 => (s.setReg .q .r11 s.regs.rdx).setRip (s.rip+3)
  | 18 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.r11 ^^^ s.regs.r10) s.undefBit.1 s.flags)).setReg .q .r11 (s.regs.r11 ^^^ s.regs.r10)).setRip (s.rip+3)
  | 19 => load s .rax (s.regs.rsi + s.regs.r11) 4
  | 20 => cmp s .q s.regs.rax s.regs.r9 3
  | 21 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip + 2 + 64) else s.setRip (s.rip + 2)
  | 22 => (s.setReg .d .rax (s.regs.r9 &&& 4294967295#64)).setRip (s.rip+3)
  | 23 => store s (s.regs.rsi + s.regs.r11) s.regs.rax 4
  | 24 => load s .rax (s.regs.rsi + s.regs.r11 + 8) 5
  | 25 => load s .rcx (s.regs.rsi + s.regs.r11 + 16) 5
  | 26 => cmp s .q s.regs.rcx (-1) 4
  | 27 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 7) else s.setRip (s.rip + 2)
  | 28 => store s (s.regs.rsi + s.regs.rcx + 8) s.regs.rax 5
  | 29 => s.setRipChecked (s.rip + 2 + 3)
  | 30 => store s (s.regs.r8) s.regs.rax 3
  | 31 => cmp s .q s.regs.rax (-1) 4
  | 32 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 5) else s.setRip (s.rip + 2)
  | 33 => store s (s.regs.rsi + s.regs.rax + 16) s.regs.rcx 5
  | 34 => cmp s .q s.regs.r11 s.regs.rdx 3
  | 35 => (s.setReg .q .rdx (if Cc.eval .b s.flags then s.regs.r11 else s.regs.rdx)).setRip (s.rip + 4)
  | 36 => ((s.setFlags (Flags.add .q s.regs.r10 s.regs.r10 s.flags)).setReg .q .r10 (s.regs.r10 + s.regs.r10)).setRip (s.rip+3)
  | 37 => ((s.setFlags (Flags.add .q s.regs.r9 1 s.flags)).setReg .q .r9 (s.regs.r9 + 1)).setRip (s.rip+4)
  | 38 => ((s.setFlags (Flags.add .q s.regs.r8 8 s.flags)).setReg .q .r8 (s.regs.r8 + 8)).setRip (s.rip+4)
  | 39 => s.setRipChecked (s.rip + 2 + delta)
  | 40 => load s .rax (s.regs.r8) 3
  | 41 => store s (s.regs.rsi + s.regs.rdx) s.regs.r9 4
  | 42 => store s (s.regs.rsi + s.regs.rdx + 8) s.regs.rax 5
  | 43 => (s.setReg .q .rcx (-1)).setRip (s.rip+7)
  | 44 => store s (s.regs.rsi + s.regs.rdx + 16) s.regs.rcx 5
  | 45 => cmp s .q s.regs.rax s.regs.rcx 3
  | 46 => if Cc.eval .e s.flags then s.setRipChecked (s.rip + 2 + 5) else s.setRip (s.rip + 2)
  | 47 => store s (s.regs.rsi + s.regs.rax + 16) s.regs.rdx 5
  | 48 => store s (s.regs.r8) s.regs.rdx 3
  | 49 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)

abbrev effect := effectWith (-84)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1500000

end Libp2p.HeapFree.X86_64
