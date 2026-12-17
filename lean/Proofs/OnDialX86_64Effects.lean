import Proofs.HandleX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.OnDialX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.OnDial.X86_64
open X86
open ShellSize.X86_64 (imul_low multiplied)
open Handle.X86_64 (shift)
open Slot.X86_64 (advanced)
set_option linter.unusedSimpArgs false

open OnStreamClose.X86_64 (cmp branch zero)

def load (s : Cpu) (d : GPR) (p n : Val) : Cpu :=
  (s.setReg .q d (s.mem.readSize .q p)).setRip (s.rip + n)

def store (s : Cpu) (p v n : Val) : Cpu :=
  ({s with mem := s.mem.writeSize .q p v} : Cpu).setRip (s.rip + n)

def callEffect (callDelta : Val) (s : Cpu) : Cpu :=
  ({ s.setReg .q .rsp (s.regs.rsp - 8) with
    mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) } : Cpu).setRip
    (s.rip + 5 + callDelta)

def jump22 (s : Cpu) := s.setRipChecked (s.rip - 20)

def effect (i : Fin 90) (s : Cpu) : Cpu :=
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp-72)).setRip (s.rip+4)
  | 1 => store s (s.regs.rsp) s.regs.rdi 4
  | 2 => store s (s.regs.rsp+8) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+16) s.regs.rdx 5
  | 4 => load s .rax (s.regs.rcx) 3
  | 5 => load s .r8 (s.regs.rsi+112) 4
  | 6 => shift s .shl .r8 10 (s.regs.r8 <<< (10 : Nat))
  | 7 => ((s.setFlags (Flags.add .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8+1)).setRip (s.rip+4)
  | 8 => store s (s.regs.rsp+32) s.regs.r8 5
  | 9 => store s (s.regs.rsp+40) s.regs.rax 5
  | 10 => (s.setReg .q .rsi (s.regs.rsp+32)).setRip (s.rip+5)
  | 11 => (s.setReg .q .rdx (s.regs.rsp+48)).setRip (s.rip+5)
  | 12 => callEffect (74902) s
  | 13 => load s .rdi (s.regs.rsp) 4
  | 14 => load s .rsi (s.regs.rsp+8) 5
  | 15 => load s .rdx (s.regs.rsp+16) 5
  | 16 => load s .rcx (s.regs.rsp+48) 5
  | 17 => load s .r8 (s.regs.rdx+16) 4
  | 18 => (s.setReg .q .r9 (s.regs.r8+24)).setRip (s.rip+4)
  | 19 => load s .r10 (s.regs.rdx) 3
  | 20 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)
  | 21 => ((s.setFlags (Flags.add .q s.regs.r9 s.regs.rdx s.flags)).setReg .q .r9 (s.regs.r9+s.regs.rdx)).setRip (s.rip+3)
  | 22 => load s .r11 (s.regs.rsi+16) 4
  | 23 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rcx s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 24 => if Cc.eval .ne s.flags then s.setRipChecked (s.rip+2+50) else s.setRip (s.rip+2)
  | 25 => (s.setFlags (Flags.sub .q s.regs.r10 32 s.flags)).setRip (s.rip+4)
  | 26 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+6+265) else s.setRip (s.rip+6)
  | 27 => store s (s.regs.r9) 32 7
  | 28 => store s (s.regs.r9+8) 9 8
  | 29 => store s (s.regs.r9+16) s.regs.r11 4
  | 30 => store s (s.regs.r9+24) 4 8
  | 31 => ((s.setFlags (Flags.add .q s.regs.r8 32 s.flags)).setReg .q .r8 (s.regs.r8+32)).setRip (s.rip+4)
  | 32 => store s (s.regs.rdx+16) s.regs.r8 4
  | 33 => s.setRipChecked (s.rip+5+225)
  | 34 => ((s.setFlags (Flags.add .q s.regs.rcx s.regs.rdi s.flags)).setReg .q .rcx (s.regs.rcx+s.regs.rdi)).setRip (s.rip+3)
  | 35 => store s (s.regs.rcx+24) s.regs.r11 4
  | 36 => load s .rax (s.regs.rsi+24) 4
  | 37 => store s (s.regs.rcx+32) s.regs.rax 4
  | 38 => load s .rax (s.regs.rsi+32) 4
  | 39 => store s (s.regs.rcx+40) s.regs.rax 4
  | 40 => load s .rax (s.regs.rsi+40) 4
  | 41 => store s (s.regs.rcx+48) s.regs.rax 4
  | 42 => load s .rax (s.regs.rsi+48) 4
  | 43 => store s (s.regs.rcx+56) s.regs.rax 4
  | 44 => load s .rax (s.regs.rsi+56) 4
  | 45 => store s (s.regs.rcx+72) s.regs.rax 4
  | 46 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 47 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+17) else s.setRip (s.rip+2)
  | 48 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 49 => (s.setReg .d .r11 ((s.mem.read (s.regs.rsi+s.regs.rax+64)).setWidth 64)).setRip (s.rip+6)
  | 50 => ({s with mem := s.mem.write (s.regs.rcx+s.regs.rax+80) (s.regs.r11.truncate 8)} : Cpu).setRip (s.rip+5)
  | 51 => jump22 s
  | 52 => load s .rax (s.regs.rsi+112) 4
  | 53 => (s.undefBit.2.setFlags (Flags.logic .q s.regs.rax s.undefBit.1 s.flags)).setRip (s.rip+3)
  | 54 => if Cc.eval .e s.flags then s.setRipChecked (s.rip+2+21) else s.setRip (s.rip+2)
  | 55 => store s (s.regs.rcx+8) 3073 8
  | 56 => load s .rax (s.regs.rsi+120) 4
  | 57 => store s (s.regs.rcx+1672) s.regs.rax 7
  | 58 => s.setRipChecked (s.rip+2+126)
  | 59 => load s .rsi (s.regs.rcx) 3
  | 60 => (s.setFlags (Flags.sub .q s.regs.r10 56 s.flags)).setRip (s.rip+4)
  | 61 => if Cc.eval .b s.flags then s.setRipChecked (s.rip+2+107) else s.setRip (s.rip+2)
  | 62 => load s .rcx (s.regs.rsp+48) 5
  | 63 => ((s.setFlags (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rdi+1296)) s.flags)).setReg .q .rcx (s.regs.rcx-(s.mem.readSize .q (s.regs.rdi+1296)))).setRip (s.rip+7)
  | 64 => (s.setReg .q .rax 7280992178).setRip (s.rip+10)
  | 65 => multiplied s .rcx s.regs.rcx s.regs.rax 4
  | 66 => shift s .shl .rcx 27 (s.regs.rcx <<< (27 : Nat))
  | 67 => shift s .shr .rcx 32 (s.regs.rcx >>> (32 : Nat))
  | 68 => shift s .shl .rsi 32 (s.regs.rsi <<< (32 : Nat))
  | 69 => ((s.undefBit.2.setFlags (Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags)).setReg .q .rcx (s.regs.rcx ||| s.regs.rsi)).setRip (s.rip+3)
  | 70 => store s (s.regs.r9) 56 7
  | 71 => store s (s.regs.r9+8) 1 8
  | 72 => store s (s.regs.r9+16) s.regs.rcx 4
  | 73 => load s .rsi (s.regs.rsp+8) 5
  | 74 => load s .rax (s.regs.rsi+24) 4
  | 75 => store s (s.regs.r9+24) s.regs.rax 4
  | 76 => load s .rax (s.regs.rsi+32) 4
  | 77 => store s (s.regs.r9+32) s.regs.rax 4
  | 78 => load s .rax (s.regs.rsi+40) 4
  | 79 => store s (s.regs.r9+40) s.regs.rax 4
  | 80 => load s .rax (s.regs.rsi+48) 4
  | 81 => store s (s.regs.r9+48) s.regs.rax 4
  | 82 => ((s.setFlags (Flags.add .q s.regs.r8 56 s.flags)).setReg .q .r8 (s.regs.r8+56)).setRip (s.rip+4)
  | 83 => store s (s.regs.rdx+16) s.regs.r8 4
  | 84 => s.setRipChecked (s.rip+2+10)
  | 85 => (s.setReg .q .rsi (s.regs.rsp+48)).setRip (s.rip+5)
  | 86 => callEffect (-1306) s
  | 87 => zero s .rax 2
  | 88 => ((s.setFlags (Flags.add .q s.regs.rsp 72 s.flags)).setReg .q .rsp (s.regs.rsp+72)).setRip (s.rip+4)
  | _ => (s.setReg .q .rsp (s.regs.rsp+8)).setRip (s.mem.readSize .q s.regs.rsp)




end Libp2p.OnDial.X86_64
