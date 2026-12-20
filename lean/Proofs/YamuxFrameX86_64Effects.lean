import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.YamuxFrameX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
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

def effect (i : Fin 262) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 264 s.flags)).setReg .q .rsp (s.regs.rsp-264)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rdx 5
  | 3 => store s (s.regs.rsp+32) s.regs.rcx 5
  | 4 => store s (s.regs.rsp+56) s.regs.rsi 5
  | 5 => load s .r8 s.regs.rsi 3
  | 6 => store s (s.regs.rsp+48) s.regs.r8 5
  | 7 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 8 => load s .r11 (s.regs.r8+1432) 7
  | 9 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 10 =>
    let v := s.regs.r9 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 11 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 12 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 1164) else s.setRip (s.rip+6)
  | 13 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 14 => shiftRight s .r9 s.regs.r9 8 4
  | 15 =>
    let v := s.regs.r9 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 16 => store s (s.regs.rsp+104) s.regs.r9 5
  | 17 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 18 => shiftRight s .r9 s.regs.r9 16 4
  | 19 =>
    let v := s.regs.r9 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 20 => shiftLeft s .r9 s.regs.r9 8 4
  | 21 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 22 => shiftRight s .r10 s.regs.r10 24 4
  | 23 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 24 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 25 => store s (s.regs.rsp+112) s.regs.r9 5
  | 26 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 27 => shiftRight s .r9 s.regs.r9 32 4
  | 28 =>
    let v := s.regs.r9 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 29 => shiftLeft s .r9 s.regs.r9 8 4
  | 30 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 31 => shiftRight s .r10 s.regs.r10 40 4
  | 32 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 33 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 34 => shiftLeft s .r9 s.regs.r9 8 4
  | 35 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 36 => shiftRight s .r10 s.regs.r10 48 4
  | 37 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 38 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 39 => shiftLeft s .r9 s.regs.r9 8 4
  | 40 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 41 => shiftRight s .r10 s.regs.r10 56 4
  | 42 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 43 => store s (s.regs.rsp+72) s.regs.r9 5
  | 44 => load s .r11 (s.regs.r8+1440) 7
  | 45 => (s.setReg .q .r9 s.regs.r11).setRip (s.rip+3)
  | 46 =>
    let v := s.regs.r9 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+7)
  | 47 => shiftLeft s .r9 s.regs.r9 8 4
  | 48 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 49 => shiftRight s .r10 s.regs.r10 8 4
  | 50 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 51 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 52 => shiftLeft s .r9 s.regs.r9 8 4
  | 53 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 54 => shiftRight s .r10 s.regs.r10 16 4
  | 55 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 56 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 57 => shiftLeft s .r9 s.regs.r9 8 4
  | 58 => (s.setReg .q .r10 s.regs.r11).setRip (s.rip+3)
  | 59 => shiftRight s .r10 s.regs.r10 24 4
  | 60 =>
    let v := s.regs.r10 &&& 255
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+7)
  | 61 =>
    let v := s.regs.r9 ||| s.regs.r10
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+3)
  | 62 => store s (s.regs.rsp+40) s.regs.r9 5
  | 63 => load s .r10 (s.regs.rsp+104) 5
  | 64 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 65 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 749) else s.setRip (s.rip+6)
  | 66 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 67 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 920) else s.setRip (s.rip+6)
  | 68 => load s .r9 (s.regs.rsp+72) 5
  | 69 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 70 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 905) else s.setRip (s.rip+6)
  | 71 => load s .r10 (s.regs.rsp+48) 5
  | 72 => store s (s.regs.rsp+64) s.regs.r10 5
  | 73 => load s .r9 (s.regs.rsp+112) 5
  | 74 =>
    let v := s.regs.r9 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 75 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 76 => ((s.setFlags (Flags.sub .q s.regs.r10 s.regs.r9 s.flags)).setReg .q .r10 (s.regs.r10-s.regs.r9)).setRip (s.rip+3)
  | 77 => store s (s.regs.rsp+80) s.regs.r10 5
  | 78 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 79 => (s.setReg .q .rdx (s.regs.rsp+88)).setRip (s.rip+5)
  | 80 => callEffect (-85413) s
  | 81 => load s .r9 (s.regs.rsp+88) 5
  | 82 => (s.setFlags (Flags.sub .q s.regs.r9 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 83 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 841) else s.setRip (s.rip+6)
  | 84 => load s .rdi (s.regs.rsp+16) 5
  | 85 => load s .r8 (s.regs.rsp+48) 5
  | 86 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 87 => load s .r10 (s.regs.rsp+112) 5
  | 88 => store s (s.regs.r8+1480) s.regs.r10 7
  | 89 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 90 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 579) else s.setRip (s.rip+6)
  | 91 => (s.setReg .q .rsi (s.regs.rsp+88)).setRip (s.rip+5)
  | 92 => (s.setReg .q .rdx (s.regs.rsp+96)).setRip (s.rip+5)
  | 93 => callEffect (-93862) s
  | 94 => load s .rdi (s.regs.rsp+16) 5
  | 95 => load s .r8 (s.regs.rsp+48) 5
  | 96 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 97 => load s .rcx (s.regs.rsp+96) 5
  | 98 => store s (s.regs.r8+1464) s.regs.rcx 7
  | 99 => load s .r9 (s.regs.rsp+88) 5
  | 100 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 101 => load s .r10 (s.regs.rsp+40) 5
  | 102 => load s .r11 (s.regs.rsp+104) 5
  | 103 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 104 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 33) else s.setRip (s.rip+2)
  | 105 => load s .r11 (s.regs.r9+72) 4
  | 106 => (s.setFlags (Flags.sub .q s.regs.r11 s.regs.r10 s.flags)).setRip (s.rip+3)
  | 107 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 5) else s.setRip (s.rip+2)
  | 108 => s.setRip (s.rip + 5 + 728)
  | 109 => store s (s.regs.r8+1472) s.regs.r10 7
  | 110 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 111 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 736) else s.setRip (s.rip+6)
  | 112 => s.setRip (s.rip + 2 + 11)
  | 113 => load s .r11 (s.regs.r9+64) 4
  | 114 => plus s .r11 s.regs.r11 s.regs.r10 3
  | 115 => store s (s.regs.r9+64) s.regs.r11 4
  | 116 => load s .r9 (s.regs.rsp+88) 5
  | 117 => store s (s.regs.rsp+64) s.regs.r9 5
  | 118 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 119 => load s .r10 (s.regs.rsp+48) 5
  | 120 => store s (s.regs.rsp+240) s.regs.r10 8
  | 121 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 122 => store s (s.regs.rsp+248) s.regs.r10 8
  | 123 => load s .r10 s.regs.r9 3
  | 124 => shiftLeft s .r10 s.regs.r10 32 4
  | 125 =>
    let v := s.regs.r10 ||| s.regs.rcx
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 126 => store s (s.regs.rsp+224) s.regs.r10 8
  | 127 => (s.setReg .q .r10 7).setRip (s.rip+7)
  | 128 => store s (s.regs.rsp+232) s.regs.r10 8
  | 129 => load s .r10 (s.regs.r8+1480) 7
  | 130 =>
    let v := s.regs.r10 &&& 8
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 131 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 132 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 356) else s.setRip (s.rip+6)
  | 133 => store s (s.regs.rsp+88) s.regs.rcx 5
  | 134 => (s.setReg .q .rcx s.regs.r9).setRip (s.rip+3)
  | 135 => load s .r10 (s.regs.rcx+312) 7
  | 136 => store s (s.regs.rsp+72) s.regs.r10 5
  | 137 => load s .r10 (s.regs.rcx+288) 7
  | 138 => store s (s.regs.rsp+80) s.regs.r10 5
  | 139 => load s .r10 (s.regs.rsp+48) 5
  | 140 => store s (s.regs.rsp+96) s.regs.r10 5
  | 141 => plus s .r10 s.regs.r10 1520 7
  | 142 => store s (s.regs.rsp+104) s.regs.r10 5
  | 143 => load s .r10 (s.regs.r8+1528) 7
  | 144 => store s (s.regs.rsp+176) s.regs.r10 8
  | 145 => load s .r10 (s.regs.r8+1544) 7
  | 146 => store s (s.regs.rsp+184) s.regs.r10 8
  | 147 => load s .r10 (s.regs.rcx+24) 4
  | 148 => store s (s.regs.rsp+128) s.regs.r10 8
  | 149 => load s .r10 (s.regs.rcx+96) 4
  | 150 => store s (s.regs.rsp+136) s.regs.r10 8
  | 151 => load s .r10 (s.regs.rcx+104) 4
  | 152 => store s (s.regs.rsp+144) s.regs.r10 8
  | 153 => load s .r10 s.regs.rcx 3
  | 154 => shiftLeft s .r10 s.regs.r10 32 4
  | 155 => shiftRight s .r10 s.regs.r10 32 4
  | 156 => store s (s.regs.rsp+152) s.regs.r10 8
  | 157 => (s.setReg .q .r10 18446744073709551615).setRip (s.rip+7)
  | 158 => store s (s.regs.rsp+192) s.regs.r10 8
  | 159 => load s .r11 (s.regs.rcx+120) 4
  | 160 => store s (s.regs.rsp+168) s.regs.r11 8
  | 161 => load s .r9 (s.regs.rdi+1312) 7
  | 162 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 163 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 164 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 165 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4
  | 166 => plus s .r11 s.regs.r11 s.regs.r9 3
  | 167 => plus s .r11 s.regs.r11 112 4
  | 168 => store s (s.regs.rsp+104) s.regs.r11 5
  | 169 => load s .r11 (s.regs.rcx+112) 4
  | 170 => store s (s.regs.rsp+160) s.regs.r11 8
  | 171 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 172 => store s (s.regs.rsp+112) s.regs.r10 5
  | 173 => (s.setFlags (Flags.sub .q s.regs.r11 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 174 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 23) else s.setRip (s.rip+2)
  | 175 => (s.setReg .q .r10 368).setRip (s.rip+7)
  | 176 => ShellSize.X86_64.multiplied s .r11 s.regs.r11 s.regs.r10 4
  | 177 => plus s .r11 s.regs.r11 s.regs.r9 3
  | 178 => plus s .r11 s.regs.r11 120 4
  | 179 => store s (s.regs.rsp+112) s.regs.r11 5
  | 180 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 181 => store s (s.regs.rsp+120) s.regs.r10 5
  | 182 => load s .r10 (s.regs.rcx+32) 4
  | 183 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 184 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 185 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 75) else s.setRip (s.rip+2)
  | 186 => load s .r10 (s.regs.rcx+56) 4
  | 187 => (s.setFlags (Flags.sub .q s.regs.r10 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 188 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 65) else s.setRip (s.rip+2)
  | 189 => (s.setReg .q .r11 184).setRip (s.rip+7)
  | 190 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4
  | 191 => load s .r11 (s.regs.rdi+1328) 7
  | 192 => plus s .r10 s.regs.r10 s.regs.r11 3
  | 193 => store s (s.regs.rsp+120) s.regs.r10 5
  | 194 => plus s .r10 s.regs.r10 s.regs.rdi 3
  | 195 => load s .r11 (s.regs.r10+80) 4
  | 196 => store s (s.regs.rsp+200) s.regs.r11 8
  | 197 => load s .r11 (s.regs.r10+88) 4
  | 198 => store s (s.regs.rsp+208) s.regs.r11 8
  | 199 => load s .r11 (s.regs.r10+72) 4
  | 200 => store s (s.regs.rsp+216) s.regs.r11 8
  | 201 => (s.setReg .q .rsi (s.regs.rsp+64)).setRip (s.rip+5)
  | 202 => load s .rdx (s.regs.rsp+24) 5
  | 203 => callEffect (-12357) s
  | 204 => s.setRip (s.rip + 5 + 252)
  | 205 => (s.setReg .q .r9 18446744073709551615).setRip (s.rip+7)
  | 206 => store s (s.regs.r8+1464) s.regs.r9 7
  | 207 => load s .r10 (s.regs.rsp+104) 5
  | 208 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 209 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 223) else s.setRip (s.rip+6)
  | 210 => load s .r10 (s.regs.rsp+40) 5
  | 211 => store s (s.regs.r8+1472) s.regs.r10 7
  | 212 => s.setRip (s.rip + 5 + 206)
  | 213 => load s .r10 (s.regs.rsp+112) 5
  | 214 =>
    let v := s.regs.r10 &&& 1
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 215 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 216 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 187) else s.setRip (s.rip+6)
  | 217 => load s .r10 (s.regs.r8+1496) 7
  | 218 => (s.setFlags (Flags.sub .q s.regs.r10 4 s.flags)).setRip (s.rip+4)
  | 219 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 170) else s.setRip (s.rip+6)
  | 220 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 221 => if Cc.ae.eval s.flags then s.setRip (s.rip + 2 + 64) else s.setRip (s.rip+2)
  | 222 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 223 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 224 => load s .r11 (s.regs.r8+1504) 7
  | 225 => shiftRight s .r11 s.regs.r11 32 4
  | 226 => shiftLeft s .r11 s.regs.r11 32 4
  | 227 =>
    let v := s.regs.r11 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)
  | 228 => store s (s.regs.r8+1504) s.regs.r11 7
  | 229 => s.setRip (s.rip + 2 + 93)
  | 230 => load s .r11 (s.regs.r8+1504) 7
  | 231 => shiftLeft s .r11 s.regs.r11 32 4
  | 232 => shiftRight s .r11 s.regs.r11 32 4
  | 233 => shiftLeft s .r9 s.regs.r9 32 4
  | 234 =>
    let v := s.regs.r11 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)
  | 235 => store s (s.regs.r8+1504) s.regs.r11 7
  | 236 => s.setRip (s.rip + 2 + 62)
  | 237 => (s.setFlags (Flags.sub .q s.regs.r10 2 s.flags)).setRip (s.rip+4)
  | 238 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 27) else s.setRip (s.rip+2)
  | 239 => load s .r11 (s.regs.r8+1512) 7
  | 240 => shiftRight s .r11 s.regs.r11 32 4
  | 241 => shiftLeft s .r11 s.regs.r11 32 4
  | 242 =>
    let v := s.regs.r11 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)
  | 243 => store s (s.regs.r8+1512) s.regs.r11 7
  | 244 => s.setRip (s.rip + 2 + 29)
  | 245 => load s .r11 (s.regs.r8+1512) 7
  | 246 => shiftLeft s .r11 s.regs.r11 32 4
  | 247 => shiftRight s .r11 s.regs.r11 32 4
  | 248 => shiftLeft s .r9 s.regs.r9 32 4
  | 249 =>
    let v := s.regs.r11 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+3)
  | 250 => store s (s.regs.r8+1512) s.regs.r11 7
  | 251 => plus s .r10 s.regs.r10 1 4
  | 252 => store s (s.regs.r8+1496) s.regs.r10 7
  | 253 => s.setRip (s.rip + 2 + 25)
  | 254 => load s .rdi (s.regs.rsp+16) 5
  | 255 => load s .rsi (s.regs.rsp+56) 5
  | 256 => load s .rdx (s.regs.rsp+24) 5
  | 257 => load s .rcx (s.regs.rsp+32) 5
  | 258 => callEffect (-87158) s
  | 259 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 260 => plus s .rsp s.regs.rsp 264 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 262).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 262).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 262).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 262).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 262).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 262).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 262).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 262).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 262).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 262).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 262).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 262).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 262).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 262).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 262).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 262).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 262).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 262).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 262).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 262).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 262).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 262).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 262).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 262).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 262).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 262).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 262).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 262).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 262).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 262).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 262).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 262).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 262).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 262).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 262).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 262).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 262).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 262).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 262).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 262).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 262).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 262).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 262).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 262).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 262).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 262).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 262).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 262).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 262).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 262).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 262).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 262).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 262).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 262).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 262).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 262).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 262).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 262).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 262).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 262).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 262).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 262).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 262).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 262).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 262).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 262).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 262).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 262).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 262).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 262).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 262).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 262).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 262).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 262).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 262).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 262).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 262).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 262).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 262).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 262).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 262).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 262).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 262).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 262).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 262).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 262).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 262).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 262).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 262).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 262).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 262).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 262).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 262).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 262).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 262).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 262).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 262).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 262).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 262).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 262).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 262).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 262).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 262).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 262).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 262).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 262).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 262).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 262).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 262).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 262).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 262).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 262).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 262).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 262).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 262).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 262).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 262).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 262).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 262).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 262).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 262).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 262).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 262).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 262).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 262).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 262).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 262).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 262).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 262).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 262).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 262).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 262).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 262).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 262).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 262).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 262).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 262).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 262).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 262).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 262).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 262).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 262).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 262).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 262).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 262).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 262).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 262).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 262).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 262).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 262).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 262).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 262).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 262).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 262).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 262).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 262).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 262).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 262).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 262).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 262).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 262).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 262).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 262).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 262).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 262).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 262).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 262).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 262).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 262).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 262).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 262).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 262).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 262).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 262).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 262).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 262).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 262).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 262).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 262).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 262).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 262).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 262).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 262).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 262).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 262).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 262).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 262).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 262).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 262).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 262).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 262).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 262).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 262).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 262).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 262).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 262).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 262).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 262).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 262).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 262).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 262).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 262).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 262).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 262).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 262).val = 204 := rfl
@[simp] theorem fin205 : (205 : Fin 262).val = 205 := rfl
@[simp] theorem fin206 : (206 : Fin 262).val = 206 := rfl
@[simp] theorem fin207 : (207 : Fin 262).val = 207 := rfl
@[simp] theorem fin208 : (208 : Fin 262).val = 208 := rfl
@[simp] theorem fin209 : (209 : Fin 262).val = 209 := rfl
@[simp] theorem fin210 : (210 : Fin 262).val = 210 := rfl
@[simp] theorem fin211 : (211 : Fin 262).val = 211 := rfl
@[simp] theorem fin212 : (212 : Fin 262).val = 212 := rfl
@[simp] theorem fin213 : (213 : Fin 262).val = 213 := rfl
@[simp] theorem fin214 : (214 : Fin 262).val = 214 := rfl
@[simp] theorem fin215 : (215 : Fin 262).val = 215 := rfl
@[simp] theorem fin216 : (216 : Fin 262).val = 216 := rfl
@[simp] theorem fin217 : (217 : Fin 262).val = 217 := rfl
@[simp] theorem fin218 : (218 : Fin 262).val = 218 := rfl
@[simp] theorem fin219 : (219 : Fin 262).val = 219 := rfl
@[simp] theorem fin220 : (220 : Fin 262).val = 220 := rfl
@[simp] theorem fin221 : (221 : Fin 262).val = 221 := rfl
@[simp] theorem fin222 : (222 : Fin 262).val = 222 := rfl
@[simp] theorem fin223 : (223 : Fin 262).val = 223 := rfl
@[simp] theorem fin224 : (224 : Fin 262).val = 224 := rfl
@[simp] theorem fin225 : (225 : Fin 262).val = 225 := rfl
@[simp] theorem fin226 : (226 : Fin 262).val = 226 := rfl
@[simp] theorem fin227 : (227 : Fin 262).val = 227 := rfl
@[simp] theorem fin228 : (228 : Fin 262).val = 228 := rfl
@[simp] theorem fin229 : (229 : Fin 262).val = 229 := rfl
@[simp] theorem fin230 : (230 : Fin 262).val = 230 := rfl
@[simp] theorem fin231 : (231 : Fin 262).val = 231 := rfl
@[simp] theorem fin232 : (232 : Fin 262).val = 232 := rfl
@[simp] theorem fin233 : (233 : Fin 262).val = 233 := rfl
@[simp] theorem fin234 : (234 : Fin 262).val = 234 := rfl
@[simp] theorem fin235 : (235 : Fin 262).val = 235 := rfl
@[simp] theorem fin236 : (236 : Fin 262).val = 236 := rfl
@[simp] theorem fin237 : (237 : Fin 262).val = 237 := rfl
@[simp] theorem fin238 : (238 : Fin 262).val = 238 := rfl
@[simp] theorem fin239 : (239 : Fin 262).val = 239 := rfl
@[simp] theorem fin240 : (240 : Fin 262).val = 240 := rfl
@[simp] theorem fin241 : (241 : Fin 262).val = 241 := rfl
@[simp] theorem fin242 : (242 : Fin 262).val = 242 := rfl
@[simp] theorem fin243 : (243 : Fin 262).val = 243 := rfl
@[simp] theorem fin244 : (244 : Fin 262).val = 244 := rfl
@[simp] theorem fin245 : (245 : Fin 262).val = 245 := rfl
@[simp] theorem fin246 : (246 : Fin 262).val = 246 := rfl
@[simp] theorem fin247 : (247 : Fin 262).val = 247 := rfl
@[simp] theorem fin248 : (248 : Fin 262).val = 248 := rfl
@[simp] theorem fin249 : (249 : Fin 262).val = 249 := rfl
@[simp] theorem fin250 : (250 : Fin 262).val = 250 := rfl
@[simp] theorem fin251 : (251 : Fin 262).val = 251 := rfl
@[simp] theorem fin252 : (252 : Fin 262).val = 252 := rfl
@[simp] theorem fin253 : (253 : Fin 262).val = 253 := rfl
@[simp] theorem fin254 : (254 : Fin 262).val = 254 := rfl
@[simp] theorem fin255 : (255 : Fin 262).val = 255 := rfl
@[simp] theorem fin256 : (256 : Fin 262).val = 256 := rfl
@[simp] theorem fin257 : (257 : Fin 262).val = 257 := rfl
@[simp] theorem fin258 : (258 : Fin 262).val = 258 := rfl
@[simp] theorem fin259 : (259 : Fin 262).val = 259 := rfl
@[simp] theorem fin260 : (260 : Fin 262).val = 260 := rfl
@[simp] theorem fin261 : (261 : Fin 262).val = 261 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_yamux_frame_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.YamuxFrame.X86_64
