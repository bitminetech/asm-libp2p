import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.CheckEventX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

namespace Libp2p.CheckEvent.X86_64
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

def plus (s : Cpu) (d : GPR) (a v n : Word) :=
  ((s.setFlags (Flags.add .q a v s.flags)).setReg .q d (a+v)).setRip (s.rip+n)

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

def shiftLeft (s : Cpu) (reg : GPR) (a : Val) (n size : Nat) : Cpu :=
  let result := a <<< n
  let next := if n = 0 then s else
    let (cf, x) := s.undefBit
    let (of, y) := x.undefBit
    let (af, z) := y.undefBit
    z.setFlags (Flags.shiftFlags .shl .q a result n cf of af z.flags)
  (next.setReg .q reg result).setRip (s.rip + BitVec.ofNat 64 size)

def effect (i : Fin 323) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 8 s.flags)).setReg .q .rsp (s.regs.rsp-8)).setRip (s.rip+4)
  | 1 => load s .rax s.regs.rsi 3
  | 2 => (s.setFlags (Flags.sub .q s.regs.rax 16 s.flags)).setRip (s.rip+4)
  | 3 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1332) else s.setRip (s.rip+6)
  | 4 => load s .rcx s.regs.rdi 3
  | 5 => (s.setFlags (Flags.sub .q s.regs.rax s.regs.rcx s.flags)).setRip (s.rip+3)
  | 6 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1320) else s.setRip (s.rip+6)
  | 7 => (s.setFlags (Flags.sub .q s.regs.rcx 24 s.flags)).setRip (s.rip+4)
  | 8 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1310) else s.setRip (s.rip+6)
  | 9 => (s.setReg .q .rax s.regs.rcx).setRip (s.rip+3)
  | 10 =>
    let v := s.regs.rax &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rax v).setRip (s.rip+4)
  | 11 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 12 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 1293) else s.setRip (s.rip+6)
  | 13 => load s .r8 (s.regs.rdi+8) 4
  | 14 => (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)
  | 15 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 16 => (s.setFlags (Flags.sub .q s.regs.rcx 56 s.flags)).setRip (s.rip+4)
  | 17 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1273) else s.setRip (s.rip+6)
  | 18 => s.setRip (s.rip + 5 + 1282)
  | 19 => (s.setFlags (Flags.sub .q s.regs.r8 2 s.flags)).setRip (s.rip+4)
  | 20 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 21 => s.setRip (s.rip + 5 + 1264)
  | 22 => (s.setFlags (Flags.sub .q s.regs.r8 3 s.flags)).setRip (s.rip+4)
  | 23 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 24 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 25 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1241) else s.setRip (s.rip+6)
  | 26 => s.setRip (s.rip + 5 + 1243)
  | 27 => (s.setFlags (Flags.sub .q s.regs.r8 4 s.flags)).setRip (s.rip+4)
  | 28 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)
  | 29 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 30 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1220) else s.setRip (s.rip+6)
  | 31 => load s .rax (s.regs.rdi+24) 4
  | 32 => (s.setFlags (Flags.sub .q s.regs.rax 65537 s.flags)).setRip (s.rip+6)
  | 33 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1204) else s.setRip (s.rip+6)
  | 34 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 35 => ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)
  | 36 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 37 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1188) else s.setRip (s.rip+6)
  | 38 => s.setRip (s.rip + 5 + 1190)
  | 39 => (s.setFlags (Flags.sub .q s.regs.r8 5 s.flags)).setRip (s.rip+4)
  | 40 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 41 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 42 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1167) else s.setRip (s.rip+6)
  | 43 => s.setRip (s.rip + 5 + 1169)
  | 44 => (s.setFlags (Flags.sub .q s.regs.r8 6 s.flags)).setRip (s.rip+4)
  | 45 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 46 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 47 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1146) else s.setRip (s.rip+6)
  | 48 => s.setRip (s.rip + 5 + 1148)
  | 49 => (s.setFlags (Flags.sub .q s.regs.r8 7 s.flags)).setRip (s.rip+4)
  | 50 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 69) else s.setRip (s.rip+2)
  | 51 => (s.setFlags (Flags.sub .q s.regs.rcx 128 s.flags)).setRip (s.rip+7)
  | 52 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1122) else s.setRip (s.rip+6)
  | 53 => load s .rax (s.regs.rdi+56) 4
  | 54 => (s.setFlags (Flags.sub .q s.regs.rax 49 s.flags)).setRip (s.rip+4)
  | 55 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1108) else s.setRip (s.rip+6)
  | 56 => load s .rax (s.regs.rdi+112) 4
  | 57 => (s.setFlags (Flags.sub .q s.regs.rax 2 s.flags)).setRip (s.rip+4)
  | 58 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1094) else s.setRip (s.rip+6)
  | 59 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 60 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)
  | 61 => load s .rax (s.regs.rdx+1520) 7
  | 62 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 63 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 1071) else s.setRip (s.rip+6)
  | 64 => s.setRip (s.rip + 5 + 1080)
  | 65 => (s.setFlags (Flags.sub .q s.regs.r8 8 s.flags)).setRip (s.rip+4)
  | 66 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 67 => s.setRip (s.rip + 5 + 1062)
  | 68 => (s.setFlags (Flags.sub .q s.regs.r8 9 s.flags)).setRip (s.rip+4)
  | 69 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 150) else s.setRip (s.rip+6)
  | 70 => (s.setFlags (Flags.sub .q s.regs.rcx 40 s.flags)).setRip (s.rip+4)
  | 71 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1035) else s.setRip (s.rip+6)
  | 72 => load s .rax (s.regs.rdi+32) 4
  | 73 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 74 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 1021) else s.setRip (s.rip+6)
  | 75 => (s.setFlags (Flags.sub .q s.regs.rax 5 s.flags)).setRip (s.rip+4)
  | 76 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 1011) else s.setRip (s.rip+6)
  | 77 => (s.setReg .q .r10 s.regs.rdi).setRip (s.rip+3)
  | 78 => plus s .r10 s.regs.r10 40 4
  | 79 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 80 => ((s.setFlags (Flags.sub .q s.regs.r9 40 s.flags)).setReg .q .r9 (s.regs.r9-40)).setRip (s.rip+4)
  | 81 => (s.setFlags (Flags.sub .q s.regs.r9 136 s.flags)).setRip (s.rip+7)
  | 82 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 984) else s.setRip (s.rip+6)
  | 83 => load s .r8 s.regs.r10 3
  | 84 => (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)
  | 85 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 971) else s.setRip (s.rip+6)
  | 86 => (s.setFlags (Flags.sub .q s.regs.r8 129 s.flags)).setRip (s.rip+7)
  | 87 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 958) else s.setRip (s.rip+6)
  | 88 => (s.setReg .q .rsi s.regs.r10).setRip (s.rip+3)
  | 89 => plus s .rsi s.regs.rsi 8 4
  | 90 => (s.setReg .d .rdx (Value.zext .b (s.mem.readSize .b s.regs.rsi))).setRip (s.rip+3)
  | 91 => (s.setFlags (Flags.sub .q s.regs.rdx 10 s.flags)).setRip (s.rip+4)
  | 92 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 938) else s.setRip (s.rip+6)
  | 93 => plus s .rsi s.regs.rsi 1 4
  | 94 => ((s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setReg .q .r8 (s.regs.r8-1)).setRip (s.rip+4)
  | 95 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 96 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-27)) else s.setRip (s.rip+2)
  | 97 => plus s .r10 s.regs.r10 136 7
  | 98 => ((s.setFlags (Flags.sub .q s.regs.r9 136 s.flags)).setReg .q .r9 (s.regs.r9-136)).setRip (s.rip+7)
  | 99 => ((s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setReg .q .rax (s.regs.rax-1)).setRip (s.rip+4)
  | 100 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 101 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-97)) else s.setRip (s.rip+2)
  | 102 => s.setRip (s.rip + 5 + 902)
  | 103 => (s.setFlags (Flags.sub .q s.regs.r8 10 s.flags)).setRip (s.rip+4)
  | 104 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 35) else s.setRip (s.rip+2)
  | 105 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 106 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 879) else s.setRip (s.rip+6)
  | 107 => load s .rax (s.regs.rdi+24) 4
  | 108 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 109 => ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)
  | 110 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 111 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 859) else s.setRip (s.rip+6)
  | 112 => s.setRip (s.rip + 5 + 861)
  | 113 => (s.setFlags (Flags.sub .q s.regs.r8 11 s.flags)).setRip (s.rip+4)
  | 114 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 115 => s.setRip (s.rip + 5 + 850)
  | 116 => (s.setFlags (Flags.sub .q s.regs.r8 12 s.flags)).setRip (s.rip+4)
  | 117 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 118 => s.setRip (s.rip + 5 + 839)
  | 119 => (s.setFlags (Flags.sub .q s.regs.r8 13 s.flags)).setRip (s.rip+4)
  | 120 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)
  | 121 => load s .rax (s.regs.rdi+16) 4
  | 122 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 123 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 812) else s.setRip (s.rip+6)
  | 124 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 125 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 800) else s.setRip (s.rip+6)
  | 126 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 127 => ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)
  | 128 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 129 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 784) else s.setRip (s.rip+6)
  | 130 => s.setRip (s.rip + 5 + 786)
  | 131 => (s.setFlags (Flags.sub .q s.regs.r8 14 s.flags)).setRip (s.rip+4)
  | 132 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)
  | 133 => load s .rax (s.regs.rdi+16) 4
  | 134 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 135 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 759) else s.setRip (s.rip+6)
  | 136 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 137 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 747) else s.setRip (s.rip+6)
  | 138 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 139 => ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)
  | 140 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 141 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 731) else s.setRip (s.rip+6)
  | 142 => s.setRip (s.rip + 5 + 733)
  | 143 => (s.setFlags (Flags.sub .q s.regs.r8 15 s.flags)).setRip (s.rip+4)
  | 144 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 117) else s.setRip (s.rip+2)
  | 145 => (s.setFlags (Flags.sub .q s.regs.rcx 72 s.flags)).setRip (s.rip+4)
  | 146 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 710) else s.setRip (s.rip+6)
  | 147 => load s .rax (s.regs.rdi+16) 4
  | 148 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 149 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 696) else s.setRip (s.rip+6)
  | 150 => (s.setFlags (Flags.sub .q s.regs.rax 33 s.flags)).setRip (s.rip+4)
  | 151 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 686) else s.setRip (s.rip+6)
  | 152 => load s .rax (s.regs.rdi+56) 4
  | 153 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 154 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 672) else s.setRip (s.rip+6)
  | 155 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 156 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 660) else s.setRip (s.rip+6)
  | 157 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 158 => ((s.setFlags (Flags.sub .q s.regs.r9 72 s.flags)).setReg .q .r9 (s.regs.r9-72)).setRip (s.rip+4)
  | 159 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 160 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 644) else s.setRip (s.rip+6)
  | 161 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)
  | 162 =>
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 163 => load s .r10 (s.regs.rdx+696) 7
  | 164 => load s .rax (s.regs.rdi+64) 4
  | 165 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 166 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 617) else s.setRip (s.rip+6)
  | 167 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 168 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 608) else s.setRip (s.rip+6)
  | 169 => s.setRip (s.rip + 5 + 610)
  | 170 => (s.setFlags (Flags.sub .q s.regs.r8 16 s.flags)).setRip (s.rip+4)
  | 171 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 39) else s.setRip (s.rip+2)
  | 172 => (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)
  | 173 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 587) else s.setRip (s.rip+6)
  | 174 => load s .rax (s.regs.rdi+24) 4
  | 175 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 176 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 573) else s.setRip (s.rip+6)
  | 177 => (s.setFlags (Flags.sub .q s.regs.rax 33 s.flags)).setRip (s.rip+4)
  | 178 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 563) else s.setRip (s.rip+6)
  | 179 => s.setRip (s.rip + 5 + 565)
  | 180 => (s.setFlags (Flags.sub .q s.regs.r8 17 s.flags)).setRip (s.rip+4)
  | 181 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 39) else s.setRip (s.rip+2)
  | 182 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 183 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 542) else s.setRip (s.rip+6)
  | 184 => load s .rax (s.regs.rdi+24) 4
  | 185 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 186 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 528) else s.setRip (s.rip+6)
  | 187 => (s.setFlags (Flags.sub .q s.regs.rax 4 s.flags)).setRip (s.rip+4)
  | 188 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 518) else s.setRip (s.rip+6)
  | 189 => s.setRip (s.rip + 5 + 520)
  | 190 => (s.setFlags (Flags.sub .q s.regs.r8 18 s.flags)).setRip (s.rip+4)
  | 191 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 15) else s.setRip (s.rip+2)
  | 192 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 193 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 497) else s.setRip (s.rip+6)
  | 194 => s.setRip (s.rip + 5 + 499)
  | 195 => (s.setFlags (Flags.sub .q s.regs.r8 19 s.flags)).setRip (s.rip+4)
  | 196 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 63) else s.setRip (s.rip+2)
  | 197 => (s.setFlags (Flags.sub .q s.regs.rcx 160 s.flags)).setRip (s.rip+7)
  | 198 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 473) else s.setRip (s.rip+6)
  | 199 => load s .rax (s.regs.rdi+16) 4
  | 200 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 201 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 459) else s.setRip (s.rip+6)
  | 202 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 203 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 447) else s.setRip (s.rip+6)
  | 204 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 205 => ((s.setFlags (Flags.sub .q s.regs.r9 160 s.flags)).setReg .q .r9 (s.regs.r9-160)).setRip (s.rip+7)
  | 206 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 207 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 428) else s.setRip (s.rip+6)
  | 208 => s.setRip (s.rip + 5 + 430)
  | 209 => (s.setFlags (Flags.sub .q s.regs.r8 20 s.flags)).setRip (s.rip+4)
  | 210 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 94) else s.setRip (s.rip+2)
  | 211 => (s.setFlags (Flags.sub .q s.regs.rcx 32 s.flags)).setRip (s.rip+4)
  | 212 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 407) else s.setRip (s.rip+6)
  | 213 => load s .rax (s.regs.rdi+16) 4
  | 214 => (s.setFlags (Flags.sub .q s.regs.rax 4 s.flags)).setRip (s.rip+4)
  | 215 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 393) else s.setRip (s.rip+6)
  | 216 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 217 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 17) else s.setRip (s.rip+2)
  | 218 => load s .rax (s.regs.rdx+1216) 7
  | 219 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 220 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 370) else s.setRip (s.rip+6)
  | 221 => load s .rax (s.regs.rdi+24) 4
  | 222 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 223 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 356) else s.setRip (s.rip+6)
  | 224 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 225 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 344) else s.setRip (s.rip+6)
  | 226 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 227 => ((s.setFlags (Flags.sub .q s.regs.r9 32 s.flags)).setReg .q .r9 (s.regs.r9-32)).setRip (s.rip+4)
  | 228 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 229 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 328) else s.setRip (s.rip+6)
  | 230 => s.setRip (s.rip + 5 + 330)
  | 231 => (s.setFlags (Flags.sub .q s.regs.r8 21 s.flags)).setRip (s.rip+4)
  | 232 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 47) else s.setRip (s.rip+2)
  | 233 => load s .rax (s.regs.rdi+16) 4
  | 234 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 235 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 303) else s.setRip (s.rip+6)
  | 236 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 237 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 291) else s.setRip (s.rip+6)
  | 238 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 239 => ((s.setFlags (Flags.sub .q s.regs.r9 24 s.flags)).setReg .q .r9 (s.regs.r9-24)).setRip (s.rip+4)
  | 240 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 241 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 275) else s.setRip (s.rip+6)
  | 242 => s.setRip (s.rip + 5 + 277)
  | 243 => (s.setFlags (Flags.sub .q s.regs.r8 22 s.flags)).setRip (s.rip+4)
  | 244 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 140) else s.setRip (s.rip+6)
  | 245 => (s.setFlags (Flags.sub .q s.regs.rcx 56 s.flags)).setRip (s.rip+4)
  | 246 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 250) else s.setRip (s.rip+6)
  | 247 => load s .rax (s.regs.rdi+24) 4
  | 248 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 249 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 236) else s.setRip (s.rip+6)
  | 250 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 251 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 224) else s.setRip (s.rip+6)
  | 252 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 253 => ((s.setFlags (Flags.sub .q s.regs.r9 56 s.flags)).setReg .q .r9 (s.regs.r9-56)).setRip (s.rip+4)
  | 254 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 255 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 208) else s.setRip (s.rip+6)
  | 256 => load s .r10 (s.regs.rdx+688) 7
  | 257 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)
  | 258 =>
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 259 => load s .rax (s.regs.rdi+32) 4
  | 260 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 261 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 181) else s.setRip (s.rip+6)
  | 262 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 263 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 172) else s.setRip (s.rip+6)
  | 264 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)
  | 265 =>
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 266 => load s .rax (s.regs.rdi+40) 4
  | 267 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 268 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 152) else s.setRip (s.rip+6)
  | 269 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 270 => if Cc.b.eval s.flags then s.setRip (s.rip + 6 + 143) else s.setRip (s.rip+6)
  | 271 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setReg .q .r9 (s.regs.r9-s.regs.rax)).setRip (s.rip+3)
  | 272 =>
    let v := s.regs.r9 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 273 => load s .rax (s.regs.rdi+48) 4
  | 274 => (s.setFlags (Flags.sub .q s.regs.r10 s.regs.rax s.flags)).setRip (s.rip+3)
  | 275 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 127) else s.setRip (s.rip+2)
  | 276 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 277 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 122) else s.setRip (s.rip+2)
  | 278 => s.setRip (s.rip + 2 + 127)
  | 279 => (s.setFlags (Flags.sub .q s.regs.r8 23 s.flags)).setRip (s.rip+4)
  | 280 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 54) else s.setRip (s.rip+2)
  | 281 => (s.setFlags (Flags.sub .q s.regs.rcx 40 s.flags)).setRip (s.rip+4)
  | 282 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 108) else s.setRip (s.rip+2)
  | 283 => load s .rax (s.regs.rdi+24) 4
  | 284 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 285 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 98) else s.setRip (s.rip+2)
  | 286 => (s.setFlags (Flags.sub .q s.regs.rax 3 s.flags)).setRip (s.rip+4)
  | 287 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 92) else s.setRip (s.rip+2)
  | 288 => load s .rax (s.regs.rdi+32) 4
  | 289 => (s.setFlags (Flags.sub .q s.regs.rax 1 s.flags)).setRip (s.rip+4)
  | 290 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 82) else s.setRip (s.rip+2)
  | 291 => (s.setFlags (Flags.sub .q s.regs.rax 257 s.flags)).setRip (s.rip+6)
  | 292 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 74) else s.setRip (s.rip+2)
  | 293 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 294 => ((s.setFlags (Flags.sub .q s.regs.r9 40 s.flags)).setReg .q .r9 (s.regs.r9-40)).setRip (s.rip+4)
  | 295 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 296 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 62) else s.setRip (s.rip+2)
  | 297 => s.setRip (s.rip + 2 + 67)
  | 298 => (s.setFlags (Flags.sub .q s.regs.r8 24 s.flags)).setRip (s.rip+4)
  | 299 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 54) else s.setRip (s.rip+2)
  | 300 => (s.setFlags (Flags.sub .q s.regs.rcx 64 s.flags)).setRip (s.rip+4)
  | 301 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 48) else s.setRip (s.rip+2)
  | 302 => load s .rax (s.regs.rdx+1520) 7
  | 303 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 304 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 35) else s.setRip (s.rip+2)
  | 305 => (s.setFlags (Flags.sub .q s.regs.rcx 65601 s.flags)).setRip (s.rip+7)
  | 306 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 26) else s.setRip (s.rip+2)
  | 307 => load s .rax (s.regs.rdi+56) 4
  | 308 => (s.setFlags (Flags.sub .q s.regs.rax 65536 s.flags)).setRip (s.rip+6)
  | 309 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 14) else s.setRip (s.rip+2)
  | 310 => (s.setReg .q .r9 s.regs.rcx).setRip (s.rip+3)
  | 311 => ((s.setFlags (Flags.sub .q s.regs.r9 64 s.flags)).setReg .q .r9 (s.regs.r9-64)).setRip (s.rip+4)
  | 312 => (s.setFlags (Flags.sub .q s.regs.r9 s.regs.rax s.flags)).setRip (s.rip+3)
  | 313 => if Cc.b.eval s.flags then s.setRip (s.rip + 2 + 2) else s.setRip (s.rip+2)
  | 314 => s.setRip (s.rip + 2 + 14)
  | 315 => (s.setReg .d .rax 2).setRip (s.rip+5)
  | 316 => s.setRip (s.rip + 2 + 16)
  | 317 => (s.setReg .d .rax 0).setRip (s.rip+5)
  | 318 => s.setRip (s.rip + 2 + 9)
  | 319 => plus s .rdi s.regs.rdi 24 4
  | 320 => callEffect 20 s
  | 321 => plus s .rsp s.regs.rsp 8 4
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 323).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 323).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 323).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 323).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 323).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 323).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 323).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 323).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 323).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 323).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 323).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 323).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 323).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 323).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 323).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 323).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 323).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 323).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 323).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 323).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 323).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 323).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 323).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 323).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 323).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 323).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 323).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 323).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 323).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 323).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 323).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 323).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 323).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 323).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 323).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 323).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 323).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 323).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 323).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 323).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 323).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 323).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 323).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 323).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 323).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 323).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 323).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 323).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 323).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 323).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 323).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 323).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 323).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 323).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 323).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 323).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 323).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 323).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 323).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 323).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 323).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 323).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 323).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 323).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 323).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 323).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 323).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 323).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 323).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 323).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 323).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 323).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 323).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 323).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 323).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 323).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 323).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 323).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 323).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 323).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 323).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 323).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 323).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 323).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 323).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 323).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 323).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 323).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 323).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 323).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 323).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 323).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 323).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 323).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 323).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 323).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 323).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 323).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 323).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 323).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 323).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 323).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 323).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 323).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 323).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 323).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 323).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 323).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 323).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 323).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 323).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 323).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 323).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 323).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 323).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 323).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 323).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 323).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 323).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 323).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 323).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 323).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 323).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 323).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 323).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 323).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 323).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 323).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 323).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 323).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 323).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 323).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 323).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 323).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 323).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 323).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 323).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 323).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 323).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 323).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 323).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 323).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 323).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 323).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 323).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 323).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 323).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 323).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 323).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 323).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 323).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 323).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 323).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 323).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 323).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 323).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 323).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 323).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 323).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 323).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 323).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 323).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 323).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 323).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 323).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 323).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 323).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 323).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 323).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 323).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 323).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 323).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 323).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 323).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 323).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 323).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 323).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 323).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 323).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 323).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 323).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 323).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 323).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 323).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 323).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 323).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 323).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 323).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 323).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 323).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 323).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 323).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 323).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 323).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 323).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 323).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 323).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 323).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 323).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 323).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 323).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 323).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 323).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 323).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 323).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 323).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 323).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 323).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 323).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 323).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 323).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 323).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 323).val = 212 := rfl
@[simp] theorem fin213 : (213 : Fin 323).val = 213 := rfl
@[simp] theorem fin214 : (214 : Fin 323).val = 214 := rfl
@[simp] theorem fin215 : (215 : Fin 323).val = 215 := rfl
@[simp] theorem fin216 : (216 : Fin 323).val = 216 := rfl
@[simp] theorem fin217 : (217 : Fin 323).val = 217 := rfl
@[simp] theorem fin218 : (218 : Fin 323).val = 218 := rfl
@[simp] theorem fin219 : (219 : Fin 323).val = 219 := rfl
@[simp] theorem fin220 : (220 : Fin 323).val = 220 := rfl
@[simp] theorem fin221 : (221 : Fin 323).val = 221 := rfl
@[simp] theorem fin222 : (222 : Fin 323).val = 222 := rfl
@[simp] theorem fin223 : (223 : Fin 323).val = 223 := rfl
@[simp] theorem fin224 : (224 : Fin 323).val = 224 := rfl
@[simp] theorem fin225 : (225 : Fin 323).val = 225 := rfl
@[simp] theorem fin226 : (226 : Fin 323).val = 226 := rfl
@[simp] theorem fin227 : (227 : Fin 323).val = 227 := rfl
@[simp] theorem fin228 : (228 : Fin 323).val = 228 := rfl
@[simp] theorem fin229 : (229 : Fin 323).val = 229 := rfl
@[simp] theorem fin230 : (230 : Fin 323).val = 230 := rfl
@[simp] theorem fin231 : (231 : Fin 323).val = 231 := rfl
@[simp] theorem fin232 : (232 : Fin 323).val = 232 := rfl
@[simp] theorem fin233 : (233 : Fin 323).val = 233 := rfl
@[simp] theorem fin234 : (234 : Fin 323).val = 234 := rfl
@[simp] theorem fin235 : (235 : Fin 323).val = 235 := rfl
@[simp] theorem fin236 : (236 : Fin 323).val = 236 := rfl
@[simp] theorem fin237 : (237 : Fin 323).val = 237 := rfl
@[simp] theorem fin238 : (238 : Fin 323).val = 238 := rfl
@[simp] theorem fin239 : (239 : Fin 323).val = 239 := rfl
@[simp] theorem fin240 : (240 : Fin 323).val = 240 := rfl
@[simp] theorem fin241 : (241 : Fin 323).val = 241 := rfl
@[simp] theorem fin242 : (242 : Fin 323).val = 242 := rfl
@[simp] theorem fin243 : (243 : Fin 323).val = 243 := rfl
@[simp] theorem fin244 : (244 : Fin 323).val = 244 := rfl
@[simp] theorem fin245 : (245 : Fin 323).val = 245 := rfl
@[simp] theorem fin246 : (246 : Fin 323).val = 246 := rfl
@[simp] theorem fin247 : (247 : Fin 323).val = 247 := rfl
@[simp] theorem fin248 : (248 : Fin 323).val = 248 := rfl
@[simp] theorem fin249 : (249 : Fin 323).val = 249 := rfl
@[simp] theorem fin250 : (250 : Fin 323).val = 250 := rfl
@[simp] theorem fin251 : (251 : Fin 323).val = 251 := rfl
@[simp] theorem fin252 : (252 : Fin 323).val = 252 := rfl
@[simp] theorem fin253 : (253 : Fin 323).val = 253 := rfl
@[simp] theorem fin254 : (254 : Fin 323).val = 254 := rfl
@[simp] theorem fin255 : (255 : Fin 323).val = 255 := rfl
@[simp] theorem fin256 : (256 : Fin 323).val = 256 := rfl
@[simp] theorem fin257 : (257 : Fin 323).val = 257 := rfl
@[simp] theorem fin258 : (258 : Fin 323).val = 258 := rfl
@[simp] theorem fin259 : (259 : Fin 323).val = 259 := rfl
@[simp] theorem fin260 : (260 : Fin 323).val = 260 := rfl
@[simp] theorem fin261 : (261 : Fin 323).val = 261 := rfl
@[simp] theorem fin262 : (262 : Fin 323).val = 262 := rfl
@[simp] theorem fin263 : (263 : Fin 323).val = 263 := rfl
@[simp] theorem fin264 : (264 : Fin 323).val = 264 := rfl
@[simp] theorem fin265 : (265 : Fin 323).val = 265 := rfl
@[simp] theorem fin266 : (266 : Fin 323).val = 266 := rfl
@[simp] theorem fin267 : (267 : Fin 323).val = 267 := rfl
@[simp] theorem fin268 : (268 : Fin 323).val = 268 := rfl
@[simp] theorem fin269 : (269 : Fin 323).val = 269 := rfl
@[simp] theorem fin270 : (270 : Fin 323).val = 270 := rfl
@[simp] theorem fin271 : (271 : Fin 323).val = 271 := rfl
@[simp] theorem fin272 : (272 : Fin 323).val = 272 := rfl
@[simp] theorem fin273 : (273 : Fin 323).val = 273 := rfl
@[simp] theorem fin274 : (274 : Fin 323).val = 274 := rfl
@[simp] theorem fin275 : (275 : Fin 323).val = 275 := rfl
@[simp] theorem fin276 : (276 : Fin 323).val = 276 := rfl
@[simp] theorem fin277 : (277 : Fin 323).val = 277 := rfl
@[simp] theorem fin278 : (278 : Fin 323).val = 278 := rfl
@[simp] theorem fin279 : (279 : Fin 323).val = 279 := rfl
@[simp] theorem fin280 : (280 : Fin 323).val = 280 := rfl
@[simp] theorem fin281 : (281 : Fin 323).val = 281 := rfl
@[simp] theorem fin282 : (282 : Fin 323).val = 282 := rfl
@[simp] theorem fin283 : (283 : Fin 323).val = 283 := rfl
@[simp] theorem fin284 : (284 : Fin 323).val = 284 := rfl
@[simp] theorem fin285 : (285 : Fin 323).val = 285 := rfl
@[simp] theorem fin286 : (286 : Fin 323).val = 286 := rfl
@[simp] theorem fin287 : (287 : Fin 323).val = 287 := rfl
@[simp] theorem fin288 : (288 : Fin 323).val = 288 := rfl
@[simp] theorem fin289 : (289 : Fin 323).val = 289 := rfl
@[simp] theorem fin290 : (290 : Fin 323).val = 290 := rfl
@[simp] theorem fin291 : (291 : Fin 323).val = 291 := rfl
@[simp] theorem fin292 : (292 : Fin 323).val = 292 := rfl
@[simp] theorem fin293 : (293 : Fin 323).val = 293 := rfl
@[simp] theorem fin294 : (294 : Fin 323).val = 294 := rfl
@[simp] theorem fin295 : (295 : Fin 323).val = 295 := rfl
@[simp] theorem fin296 : (296 : Fin 323).val = 296 := rfl
@[simp] theorem fin297 : (297 : Fin 323).val = 297 := rfl
@[simp] theorem fin298 : (298 : Fin 323).val = 298 := rfl
@[simp] theorem fin299 : (299 : Fin 323).val = 299 := rfl
@[simp] theorem fin300 : (300 : Fin 323).val = 300 := rfl
@[simp] theorem fin301 : (301 : Fin 323).val = 301 := rfl
@[simp] theorem fin302 : (302 : Fin 323).val = 302 := rfl
@[simp] theorem fin303 : (303 : Fin 323).val = 303 := rfl
@[simp] theorem fin304 : (304 : Fin 323).val = 304 := rfl
@[simp] theorem fin305 : (305 : Fin 323).val = 305 := rfl
@[simp] theorem fin306 : (306 : Fin 323).val = 306 := rfl
@[simp] theorem fin307 : (307 : Fin 323).val = 307 := rfl
@[simp] theorem fin308 : (308 : Fin 323).val = 308 := rfl
@[simp] theorem fin309 : (309 : Fin 323).val = 309 := rfl
@[simp] theorem fin310 : (310 : Fin 323).val = 310 := rfl
@[simp] theorem fin311 : (311 : Fin 323).val = 311 := rfl
@[simp] theorem fin312 : (312 : Fin 323).val = 312 := rfl
@[simp] theorem fin313 : (313 : Fin 323).val = 313 := rfl
@[simp] theorem fin314 : (314 : Fin 323).val = 314 := rfl
@[simp] theorem fin315 : (315 : Fin 323).val = 315 := rfl
@[simp] theorem fin316 : (316 : Fin 323).val = 316 := rfl
@[simp] theorem fin317 : (317 : Fin 323).val = 317 := rfl
@[simp] theorem fin318 : (318 : Fin 323).val = 318 := rfl
@[simp] theorem fin319 : (319 : Fin 323).val = 319 := rfl
@[simp] theorem fin320 : (320 : Fin 323).val = 320 := rfl
@[simp] theorem fin321 : (321 : Fin 323).val = 321 := rfl
@[simp] theorem fin322 : (322 : Fin 323).val = 322 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_check_event_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.CheckEvent.X86_64
