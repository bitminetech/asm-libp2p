import Proofs.MsPutX86_64Steps
import Proofs.OnStreamCloseX86_64Steps
import Proofs.VarintPutX86_64
import Models.RpcPartialX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.ShellAddressX86_64Steps

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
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

def effect (i : Fin 205) (s : Cpu) : Cpu :=
  let p := s.regs.rsp
  match i.val with
  | 0 => ((s.setFlags (Flags.sub .q s.regs.rsp 504 s.flags)).setReg .q .rsp (s.regs.rsp-504)).setRip (s.rip+7)
  | 1 => store s (s.regs.rsp+16) s.regs.rdi 5
  | 2 => store s (s.regs.rsp+24) s.regs.rsi 5
  | 3 => store s (s.regs.rsp+32) s.regs.rdx 5
  | 4 => store s (s.regs.rsp+40) s.regs.rcx 5
  | 5 => load s .r8 (s.regs.rdi+1216) 7
  | 6 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 7 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 950) else s.setRip (s.rip+6)
  | 8 => load s .r9 s.regs.rsi 3
  | 9 => load s .r8 (s.regs.rdi+1328) 7
  | 10 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 11 => (s.setReg .q .r10 s.regs.r9).setRip (s.rip+3)
  | 12 => (s.setReg .q .r11 184).setRip (s.rip+7)
  | 13 => ShellSize.X86_64.multiplied s .r10 s.regs.r10 s.regs.r11 4
  | 14 => plus s .r8 s.regs.r8 s.regs.r10 3
  | 15 => load s .r11 (s.regs.r8+72) 4
  | 16 =>
    let v := s.regs.r11 &&& 64
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r11 v).setRip (s.rip+4)
  | 17 => (s.setFlags (Flags.sub .q s.regs.r11 0 s.flags)).setRip (s.rip+4)
  | 18 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 902) else s.setRip (s.rip+6)
  | 19 => load s .r10 s.regs.r8 3
  | 20 => shiftLeft s .r10 s.regs.r10 32 4
  | 21 =>
    let v := s.regs.r10 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+3)
  | 22 => store s (s.regs.rsp+48) s.regs.r10 5
  | 23 => load s .r8 (s.regs.rsi+8) 4
  | 24 => store s (s.regs.rsp+56) s.regs.r8 5
  | 25 => load s .r9 (s.regs.rsi+16) 4
  | 26 => store s (s.regs.rsp+64) s.regs.r9 5
  | 27 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 28 => store s (s.regs.rsp+72) s.regs.r10 5
  | 29 => store s (s.regs.rsp+80) s.regs.r10 5
  | 30 => store s (s.regs.rsp+88) s.regs.r10 5
  | 31 => store s (s.regs.rsp+96) s.regs.r10 5
  | 32 => store s (s.regs.rsp+104) s.regs.r10 5
  | 33 => store s (s.regs.rsp+112) s.regs.r10 5
  | 34 => store s (s.regs.rsp+120) s.regs.r10 5
  | 35 => store s (s.regs.rsp+128) s.regs.r10 8
  | 36 => store s (s.regs.rsp+136) s.regs.r10 8
  | 37 => load s .rdi (s.regs.rsp+16) 5
  | 38 => load s .r8 (s.regs.rsp+56) 5
  | 39 => plus s .rdi s.regs.rdi s.regs.r8 3
  | 40 =>
    let v := s.regs.rdi &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .rdi v).setRip (s.rip+4)
  | 41 =>
    let v := s.regs.r8 &&& 7
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+4)
  | 42 => store s (s.regs.rsp+144) s.regs.r8 8
  | 43 => load s .r9 (s.regs.rsp+64) 5
  | 44 => store s (s.regs.rsp+152) s.regs.r9 8
  | 45 => (s.setReg .q .rsi (s.regs.rsp+144)).setRip (s.rip+8)
  | 46 => callEffect (-36478) s
  | 47 => load s .r8 (s.regs.rsp+144) 8
  | 48 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 49 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 180) else s.setRip (s.rip+6)
  | 50 => (s.setFlags (Flags.sub .q s.regs.r8 1 s.flags)).setRip (s.rip+4)
  | 51 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 728) else s.setRip (s.rip+6)
  | 52 => load s .r8 (s.regs.rsp+56) 5
  | 53 => load s .r9 (s.regs.rsp+64) 5
  | 54 => load s .r10 (s.regs.rsp+184) 8
  | 55 => ((s.setFlags (Flags.sub .q s.regs.r9 s.regs.r10 s.flags)).setReg .q .r9 (s.regs.r9-s.regs.r10)).setRip (s.rip+3)
  | 56 => store s (s.regs.rsp+64) s.regs.r9 5
  | 57 => plus s .r10 s.regs.r10 s.regs.r8 3
  | 58 => store s (s.regs.rsp+56) s.regs.r10 5
  | 59 => load s .r9 (s.regs.rsp+160) 8
  | 60 => (s.setFlags (Flags.sub .q s.regs.r9 2 s.flags)).setRip (s.rip+4)
  | 61 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-135)) else s.setRip (s.rip+6)
  | 62 => load s .r9 (s.regs.rsp+152) 8
  | 63 => load s .r10 (s.regs.rsp+168) 8
  | 64 => plus s .r8 s.regs.r8 s.regs.r10 3
  | 65 => load s .r11 (s.regs.rsp+176) 8
  | 66 => (s.setFlags (Flags.sub .q s.regs.r9 1 s.flags)).setRip (s.rip+4)
  | 67 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 37) else s.setRip (s.rip+2)
  | 68 => (s.setFlags (Flags.sub .q s.regs.r9 2 s.flags)).setRip (s.rip+4)
  | 69 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 49) else s.setRip (s.rip+2)
  | 70 => (s.setFlags (Flags.sub .q s.regs.r9 3 s.flags)).setRip (s.rip+4)
  | 71 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 58) else s.setRip (s.rip+2)
  | 72 => (s.setFlags (Flags.sub .q s.regs.r9 4 s.flags)).setRip (s.rip+4)
  | 73 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + (-190)) else s.setRip (s.rip+6)
  | 74 => store s (s.regs.rsp+104) s.regs.r8 5
  | 75 => store s (s.regs.rsp+112) s.regs.r11 5
  | 76 => s.setRip (s.rip + 5 + (-205))
  | 77 => store s (s.regs.rsp+120) s.regs.r8 5
  | 78 => store s (s.regs.rsp+128) s.regs.r11 8
  | 79 => s.setRip (s.rip + 5 + (-223))
  | 80 => store s (s.regs.rsp+72) s.regs.r8 5
  | 81 => store s (s.regs.rsp+80) s.regs.r11 5
  | 82 => s.setRip (s.rip + 5 + (-238))
  | 83 => store s (s.regs.rsp+88) s.regs.r8 5
  | 84 => store s (s.regs.rsp+96) s.regs.r11 5
  | 85 => s.setRip (s.rip + 5 + (-253))
  | 86 => load s .r9 (s.regs.rsp+72) 5
  | 87 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 88 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 543) else s.setRip (s.rip+6)
  | 89 => load s .r10 (s.regs.rsp+128) 8
  | 90 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 91 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 525) else s.setRip (s.rip+6)
  | 92 => (s.setFlags (Flags.sub .q s.regs.r10 257 s.flags)).setRip (s.rip+7)
  | 93 => if Cc.ae.eval s.flags then s.setRip (s.rip + 6 + 512) else s.setRip (s.rip+6)
  | 94 => load s .r8 (s.regs.rsp+16) 5
  | 95 => load s .r9 (s.regs.rsp+120) 5
  | 96 => plus s .r8 s.regs.r8 s.regs.r9 3
  | 97 => (s.setReg .q .r9 (s.regs.rsp+208)).setRip (s.rip+8)
  | 98 => store s (s.regs.rsp+192) s.regs.r10 8
  | 99 => (s.setReg .q .r11 (Value.zext .b (s.mem.readSize .b s.regs.r8))).setRip (s.rip+4)
  | 100 => ({s with mem := s.mem.writeSize .b s.regs.r9 (Value.trunc .b s.regs.r11)} : Cpu).setRip (s.rip+3)
  | 101 => plus s .r8 s.regs.r8 1 4
  | 102 => plus s .r9 s.regs.r9 1 4
  | 103 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 104 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 105 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-25)) else s.setRip (s.rip+2)
  | 106 => (s.setReg .q .rdi (s.regs.rsp+208)).setRip (s.rip+8)
  | 107 => (s.setReg .q .rsi (s.regs.rsp+192)).setRip (s.rip+8)
  | 108 => (s.setReg .q .rdx (s.regs.rsp+200)).setRip (s.rip+8)
  | 109 => callEffect (-123093) s
  | 110 => load s .rdi (s.regs.rsp+16) 5
  | 111 => (s.setReg .q .rsi (s.regs.rsp+192)).setRip (s.rip+8)
  | 112 => (s.setReg .q .rdx (s.regs.rsp+464)).setRip (s.rip+8)
  | 113 => callEffect (-75023) s
  | 114 => load s .r8 (s.regs.rsp+464) 8
  | 115 => (s.setFlags (Flags.sub .q s.regs.r8 18446744073709551615 s.flags)).setRip (s.rip+4)
  | 116 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 101) else s.setRip (s.rip+2)
  | 117 => load s .rdi (s.regs.rsp+16) 5
  | 118 => load s .rsi (s.regs.rsp+24) 5
  | 119 => load s .r9 s.regs.rsi 3
  | 120 => load s .r10 (s.regs.rdi+1352) 7
  | 121 => ShellSize.X86_64.multiplied s .r9 s.regs.r9 s.regs.r10 4
  | 122 => plus s .r9 s.regs.r9 s.regs.r8 3
  | 123 => shiftLeft s .r9 s.regs.r9 6 4
  | 124 => load s .r10 (s.regs.rdi+1360) 7
  | 125 => plus s .r9 s.regs.r9 s.regs.r10 3
  | 126 => plus s .r9 s.regs.r9 s.regs.rdi 3
  | 127 => load s .r10 s.regs.r9 3
  | 128 => shiftRight s .r10 s.regs.r10 3 4
  | 129 =>
    let v := s.regs.r10 &&& 3
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r10 v).setRip (s.rip+4)
  | 130 => store s (s.regs.rsp+136) s.regs.r10 8
  | 131 => (s.setReg .q .r11 456).setRip (s.rip+7)
  | 132 => ShellSize.X86_64.multiplied s .r8 s.regs.r8 s.regs.r11 4
  | 133 => load s .r9 (s.regs.rdi+1344) 7
  | 134 => plus s .r8 s.regs.r8 s.regs.r9 3
  | 135 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 136 => load s .r9 (s.regs.r8+8) 4
  | 137 =>
    let v := s.regs.r9 &&& 4
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r9 v).setRip (s.rip+4)
  | 138 => (s.setFlags (Flags.sub .q s.regs.r9 0 s.flags)).setRip (s.rip+4)
  | 139 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + 12) else s.setRip (s.rip+2)
  | 140 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 141 => store s (s.regs.rsp+96) s.regs.r10 5
  | 142 => load s .r8 (s.regs.rsp+112) 5
  | 143 => load s .r9 (s.regs.rsp+96) 5
  | 144 =>
    let v := s.regs.r8 ||| s.regs.r9
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+3)
  | 145 => (s.setFlags (Flags.sub .q s.regs.r8 0 s.flags)).setRip (s.rip+4)
  | 146 => if Cc.e.eval s.flags then s.setRip (s.rip + 6 + 253) else s.setRip (s.rip+6)
  | 147 => load s .rdi (s.regs.rsp+32) 5
  | 148 => load s .r8 (s.regs.rdi+8) 4
  | 149 => load s .r9 (s.regs.rdi+16) 4
  | 150 => plus s .r8 s.regs.r8 s.regs.r9 3
  | 151 => plus s .r8 s.regs.r8 s.regs.rdi 3
  | 152 => store s (s.regs.rsp+488) s.regs.r8 8
  | 153 => load s .r8 (s.regs.rsp+128) 8
  | 154 => plus s .r8 s.regs.r8 95 4
  | 155 =>
    let v := s.regs.r8 &&& 18446744073709551608
    let next := s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)
    (next.setReg .q .r8 v).setRip (s.rip+4)
  | 156 => store s (s.regs.rsp+472) s.regs.r8 8
  | 157 => (s.setReg .q .r10 20).setRip (s.rip+7)
  | 158 => store s (s.regs.rsp+480) s.regs.r10 8
  | 159 => (s.setReg .q .rsi (s.regs.rsp+472)).setRip (s.rip+8)
  | 160 => callEffect (-122116) s
  | 161 => (s.setFlags (Flags.sub .q s.regs.rax 0 s.flags)).setRip (s.rip+4)
  | 162 => if Cc.ne.eval s.flags then s.setRip (s.rip + 6 + 186) else s.setRip (s.rip+6)
  | 163 => load s .r8 (s.regs.rsp+488) 8
  | 164 => load s .r10 (s.regs.rsp+48) 5
  | 165 => store s (s.regs.r8+16) s.regs.r10 4
  | 166 => load s .r10 (s.regs.rsp+136) 8
  | 167 => store s (s.regs.r8+24) s.regs.r10 4
  | 168 => load s .r10 (s.regs.rsp+128) 8
  | 169 => store s (s.regs.r8+32) s.regs.r10 4
  | 170 => load s .r10 (s.regs.rsp+72) 5
  | 171 => store s (s.regs.r8+40) s.regs.r10 4
  | 172 => load s .r10 (s.regs.rsp+80) 5
  | 173 => store s (s.regs.r8+48) s.regs.r10 4
  | 174 => load s .r10 (s.regs.rsp+112) 5
  | 175 => store s (s.regs.r8+64) s.regs.r10 4
  | 176 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 177 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 9) else s.setRip (s.rip+2)
  | 178 => load s .r11 (s.regs.rsp+104) 5
  | 179 => store s (s.regs.r8+56) s.regs.r11 4
  | 180 => load s .r10 (s.regs.rsp+96) 5
  | 181 => store s (s.regs.r8+80) s.regs.r10 4
  | 182 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 183 => if Cc.e.eval s.flags then s.setRip (s.rip + 2 + 9) else s.setRip (s.rip+2)
  | 184 => load s .r11 (s.regs.rsp+88) 5
  | 185 => store s (s.regs.r8+72) s.regs.r11 4
  | 186 => (s.setReg .q .r9 s.regs.r8).setRip (s.rip+3)
  | 187 => plus s .r9 s.regs.r9 88 4
  | 188 => (s.setReg .q .r8 (s.regs.rsp+208)).setRip (s.rip+8)
  | 189 => load s .r10 (s.regs.rsp+128) 8
  | 190 => (s.setReg .q .r11 (Value.zext .b (s.mem.readSize .b s.regs.r8))).setRip (s.rip+4)
  | 191 => ({s with mem := s.mem.writeSize .b s.regs.r9 (Value.trunc .b s.regs.r11)} : Cpu).setRip (s.rip+3)
  | 192 => plus s .r8 s.regs.r8 1 4
  | 193 => plus s .r9 s.regs.r9 1 4
  | 194 => ((s.setFlags (Flags.sub .q s.regs.r10 1 s.flags)).setReg .q .r10 (s.regs.r10-1)).setRip (s.rip+4)
  | 195 => (s.setFlags (Flags.sub .q s.regs.r10 0 s.flags)).setRip (s.rip+4)
  | 196 => if Cc.ne.eval s.flags then s.setRip (s.rip + 2 + (-25)) else s.setRip (s.rip+2)
  | 197 => (s.setReg .q .r10 1).setRip (s.rip+7)
  | 198 => s.setRip (s.rip + 2 + 7)
  | 199 => (s.setReg .q .r10 0).setRip (s.rip+7)
  | 200 => load s .rcx (s.regs.rsp+40) 5
  | 201 => store s s.regs.rcx s.regs.r10 3
  | 202 => (s.setReg .q .rax 0).setRip (s.rip+7)
  | 203 => plus s .rsp s.regs.rsp 504 7
  | _ => (s.setReg .q .rsp (p + 8)).setRip (s.mem.readSize .q p)

@[simp] theorem fin0 : (0 : Fin 205).val = 0 := rfl
@[simp] theorem fin1 : (1 : Fin 205).val = 1 := rfl
@[simp] theorem fin2 : (2 : Fin 205).val = 2 := rfl
@[simp] theorem fin3 : (3 : Fin 205).val = 3 := rfl
@[simp] theorem fin4 : (4 : Fin 205).val = 4 := rfl
@[simp] theorem fin5 : (5 : Fin 205).val = 5 := rfl
@[simp] theorem fin6 : (6 : Fin 205).val = 6 := rfl
@[simp] theorem fin7 : (7 : Fin 205).val = 7 := rfl
@[simp] theorem fin8 : (8 : Fin 205).val = 8 := rfl
@[simp] theorem fin9 : (9 : Fin 205).val = 9 := rfl
@[simp] theorem fin10 : (10 : Fin 205).val = 10 := rfl
@[simp] theorem fin11 : (11 : Fin 205).val = 11 := rfl
@[simp] theorem fin12 : (12 : Fin 205).val = 12 := rfl
@[simp] theorem fin13 : (13 : Fin 205).val = 13 := rfl
@[simp] theorem fin14 : (14 : Fin 205).val = 14 := rfl
@[simp] theorem fin15 : (15 : Fin 205).val = 15 := rfl
@[simp] theorem fin16 : (16 : Fin 205).val = 16 := rfl
@[simp] theorem fin17 : (17 : Fin 205).val = 17 := rfl
@[simp] theorem fin18 : (18 : Fin 205).val = 18 := rfl
@[simp] theorem fin19 : (19 : Fin 205).val = 19 := rfl
@[simp] theorem fin20 : (20 : Fin 205).val = 20 := rfl
@[simp] theorem fin21 : (21 : Fin 205).val = 21 := rfl
@[simp] theorem fin22 : (22 : Fin 205).val = 22 := rfl
@[simp] theorem fin23 : (23 : Fin 205).val = 23 := rfl
@[simp] theorem fin24 : (24 : Fin 205).val = 24 := rfl
@[simp] theorem fin25 : (25 : Fin 205).val = 25 := rfl
@[simp] theorem fin26 : (26 : Fin 205).val = 26 := rfl
@[simp] theorem fin27 : (27 : Fin 205).val = 27 := rfl
@[simp] theorem fin28 : (28 : Fin 205).val = 28 := rfl
@[simp] theorem fin29 : (29 : Fin 205).val = 29 := rfl
@[simp] theorem fin30 : (30 : Fin 205).val = 30 := rfl
@[simp] theorem fin31 : (31 : Fin 205).val = 31 := rfl
@[simp] theorem fin32 : (32 : Fin 205).val = 32 := rfl
@[simp] theorem fin33 : (33 : Fin 205).val = 33 := rfl
@[simp] theorem fin34 : (34 : Fin 205).val = 34 := rfl
@[simp] theorem fin35 : (35 : Fin 205).val = 35 := rfl
@[simp] theorem fin36 : (36 : Fin 205).val = 36 := rfl
@[simp] theorem fin37 : (37 : Fin 205).val = 37 := rfl
@[simp] theorem fin38 : (38 : Fin 205).val = 38 := rfl
@[simp] theorem fin39 : (39 : Fin 205).val = 39 := rfl
@[simp] theorem fin40 : (40 : Fin 205).val = 40 := rfl
@[simp] theorem fin41 : (41 : Fin 205).val = 41 := rfl
@[simp] theorem fin42 : (42 : Fin 205).val = 42 := rfl
@[simp] theorem fin43 : (43 : Fin 205).val = 43 := rfl
@[simp] theorem fin44 : (44 : Fin 205).val = 44 := rfl
@[simp] theorem fin45 : (45 : Fin 205).val = 45 := rfl
@[simp] theorem fin46 : (46 : Fin 205).val = 46 := rfl
@[simp] theorem fin47 : (47 : Fin 205).val = 47 := rfl
@[simp] theorem fin48 : (48 : Fin 205).val = 48 := rfl
@[simp] theorem fin49 : (49 : Fin 205).val = 49 := rfl
@[simp] theorem fin50 : (50 : Fin 205).val = 50 := rfl
@[simp] theorem fin51 : (51 : Fin 205).val = 51 := rfl
@[simp] theorem fin52 : (52 : Fin 205).val = 52 := rfl
@[simp] theorem fin53 : (53 : Fin 205).val = 53 := rfl
@[simp] theorem fin54 : (54 : Fin 205).val = 54 := rfl
@[simp] theorem fin55 : (55 : Fin 205).val = 55 := rfl
@[simp] theorem fin56 : (56 : Fin 205).val = 56 := rfl
@[simp] theorem fin57 : (57 : Fin 205).val = 57 := rfl
@[simp] theorem fin58 : (58 : Fin 205).val = 58 := rfl
@[simp] theorem fin59 : (59 : Fin 205).val = 59 := rfl
@[simp] theorem fin60 : (60 : Fin 205).val = 60 := rfl
@[simp] theorem fin61 : (61 : Fin 205).val = 61 := rfl
@[simp] theorem fin62 : (62 : Fin 205).val = 62 := rfl
@[simp] theorem fin63 : (63 : Fin 205).val = 63 := rfl
@[simp] theorem fin64 : (64 : Fin 205).val = 64 := rfl
@[simp] theorem fin65 : (65 : Fin 205).val = 65 := rfl
@[simp] theorem fin66 : (66 : Fin 205).val = 66 := rfl
@[simp] theorem fin67 : (67 : Fin 205).val = 67 := rfl
@[simp] theorem fin68 : (68 : Fin 205).val = 68 := rfl
@[simp] theorem fin69 : (69 : Fin 205).val = 69 := rfl
@[simp] theorem fin70 : (70 : Fin 205).val = 70 := rfl
@[simp] theorem fin71 : (71 : Fin 205).val = 71 := rfl
@[simp] theorem fin72 : (72 : Fin 205).val = 72 := rfl
@[simp] theorem fin73 : (73 : Fin 205).val = 73 := rfl
@[simp] theorem fin74 : (74 : Fin 205).val = 74 := rfl
@[simp] theorem fin75 : (75 : Fin 205).val = 75 := rfl
@[simp] theorem fin76 : (76 : Fin 205).val = 76 := rfl
@[simp] theorem fin77 : (77 : Fin 205).val = 77 := rfl
@[simp] theorem fin78 : (78 : Fin 205).val = 78 := rfl
@[simp] theorem fin79 : (79 : Fin 205).val = 79 := rfl
@[simp] theorem fin80 : (80 : Fin 205).val = 80 := rfl
@[simp] theorem fin81 : (81 : Fin 205).val = 81 := rfl
@[simp] theorem fin82 : (82 : Fin 205).val = 82 := rfl
@[simp] theorem fin83 : (83 : Fin 205).val = 83 := rfl
@[simp] theorem fin84 : (84 : Fin 205).val = 84 := rfl
@[simp] theorem fin85 : (85 : Fin 205).val = 85 := rfl
@[simp] theorem fin86 : (86 : Fin 205).val = 86 := rfl
@[simp] theorem fin87 : (87 : Fin 205).val = 87 := rfl
@[simp] theorem fin88 : (88 : Fin 205).val = 88 := rfl
@[simp] theorem fin89 : (89 : Fin 205).val = 89 := rfl
@[simp] theorem fin90 : (90 : Fin 205).val = 90 := rfl
@[simp] theorem fin91 : (91 : Fin 205).val = 91 := rfl
@[simp] theorem fin92 : (92 : Fin 205).val = 92 := rfl
@[simp] theorem fin93 : (93 : Fin 205).val = 93 := rfl
@[simp] theorem fin94 : (94 : Fin 205).val = 94 := rfl
@[simp] theorem fin95 : (95 : Fin 205).val = 95 := rfl
@[simp] theorem fin96 : (96 : Fin 205).val = 96 := rfl
@[simp] theorem fin97 : (97 : Fin 205).val = 97 := rfl
@[simp] theorem fin98 : (98 : Fin 205).val = 98 := rfl
@[simp] theorem fin99 : (99 : Fin 205).val = 99 := rfl
@[simp] theorem fin100 : (100 : Fin 205).val = 100 := rfl
@[simp] theorem fin101 : (101 : Fin 205).val = 101 := rfl
@[simp] theorem fin102 : (102 : Fin 205).val = 102 := rfl
@[simp] theorem fin103 : (103 : Fin 205).val = 103 := rfl
@[simp] theorem fin104 : (104 : Fin 205).val = 104 := rfl
@[simp] theorem fin105 : (105 : Fin 205).val = 105 := rfl
@[simp] theorem fin106 : (106 : Fin 205).val = 106 := rfl
@[simp] theorem fin107 : (107 : Fin 205).val = 107 := rfl
@[simp] theorem fin108 : (108 : Fin 205).val = 108 := rfl
@[simp] theorem fin109 : (109 : Fin 205).val = 109 := rfl
@[simp] theorem fin110 : (110 : Fin 205).val = 110 := rfl
@[simp] theorem fin111 : (111 : Fin 205).val = 111 := rfl
@[simp] theorem fin112 : (112 : Fin 205).val = 112 := rfl
@[simp] theorem fin113 : (113 : Fin 205).val = 113 := rfl
@[simp] theorem fin114 : (114 : Fin 205).val = 114 := rfl
@[simp] theorem fin115 : (115 : Fin 205).val = 115 := rfl
@[simp] theorem fin116 : (116 : Fin 205).val = 116 := rfl
@[simp] theorem fin117 : (117 : Fin 205).val = 117 := rfl
@[simp] theorem fin118 : (118 : Fin 205).val = 118 := rfl
@[simp] theorem fin119 : (119 : Fin 205).val = 119 := rfl
@[simp] theorem fin120 : (120 : Fin 205).val = 120 := rfl
@[simp] theorem fin121 : (121 : Fin 205).val = 121 := rfl
@[simp] theorem fin122 : (122 : Fin 205).val = 122 := rfl
@[simp] theorem fin123 : (123 : Fin 205).val = 123 := rfl
@[simp] theorem fin124 : (124 : Fin 205).val = 124 := rfl
@[simp] theorem fin125 : (125 : Fin 205).val = 125 := rfl
@[simp] theorem fin126 : (126 : Fin 205).val = 126 := rfl
@[simp] theorem fin127 : (127 : Fin 205).val = 127 := rfl
@[simp] theorem fin128 : (128 : Fin 205).val = 128 := rfl
@[simp] theorem fin129 : (129 : Fin 205).val = 129 := rfl
@[simp] theorem fin130 : (130 : Fin 205).val = 130 := rfl
@[simp] theorem fin131 : (131 : Fin 205).val = 131 := rfl
@[simp] theorem fin132 : (132 : Fin 205).val = 132 := rfl
@[simp] theorem fin133 : (133 : Fin 205).val = 133 := rfl
@[simp] theorem fin134 : (134 : Fin 205).val = 134 := rfl
@[simp] theorem fin135 : (135 : Fin 205).val = 135 := rfl
@[simp] theorem fin136 : (136 : Fin 205).val = 136 := rfl
@[simp] theorem fin137 : (137 : Fin 205).val = 137 := rfl
@[simp] theorem fin138 : (138 : Fin 205).val = 138 := rfl
@[simp] theorem fin139 : (139 : Fin 205).val = 139 := rfl
@[simp] theorem fin140 : (140 : Fin 205).val = 140 := rfl
@[simp] theorem fin141 : (141 : Fin 205).val = 141 := rfl
@[simp] theorem fin142 : (142 : Fin 205).val = 142 := rfl
@[simp] theorem fin143 : (143 : Fin 205).val = 143 := rfl
@[simp] theorem fin144 : (144 : Fin 205).val = 144 := rfl
@[simp] theorem fin145 : (145 : Fin 205).val = 145 := rfl
@[simp] theorem fin146 : (146 : Fin 205).val = 146 := rfl
@[simp] theorem fin147 : (147 : Fin 205).val = 147 := rfl
@[simp] theorem fin148 : (148 : Fin 205).val = 148 := rfl
@[simp] theorem fin149 : (149 : Fin 205).val = 149 := rfl
@[simp] theorem fin150 : (150 : Fin 205).val = 150 := rfl
@[simp] theorem fin151 : (151 : Fin 205).val = 151 := rfl
@[simp] theorem fin152 : (152 : Fin 205).val = 152 := rfl
@[simp] theorem fin153 : (153 : Fin 205).val = 153 := rfl
@[simp] theorem fin154 : (154 : Fin 205).val = 154 := rfl
@[simp] theorem fin155 : (155 : Fin 205).val = 155 := rfl
@[simp] theorem fin156 : (156 : Fin 205).val = 156 := rfl
@[simp] theorem fin157 : (157 : Fin 205).val = 157 := rfl
@[simp] theorem fin158 : (158 : Fin 205).val = 158 := rfl
@[simp] theorem fin159 : (159 : Fin 205).val = 159 := rfl
@[simp] theorem fin160 : (160 : Fin 205).val = 160 := rfl
@[simp] theorem fin161 : (161 : Fin 205).val = 161 := rfl
@[simp] theorem fin162 : (162 : Fin 205).val = 162 := rfl
@[simp] theorem fin163 : (163 : Fin 205).val = 163 := rfl
@[simp] theorem fin164 : (164 : Fin 205).val = 164 := rfl
@[simp] theorem fin165 : (165 : Fin 205).val = 165 := rfl
@[simp] theorem fin166 : (166 : Fin 205).val = 166 := rfl
@[simp] theorem fin167 : (167 : Fin 205).val = 167 := rfl
@[simp] theorem fin168 : (168 : Fin 205).val = 168 := rfl
@[simp] theorem fin169 : (169 : Fin 205).val = 169 := rfl
@[simp] theorem fin170 : (170 : Fin 205).val = 170 := rfl
@[simp] theorem fin171 : (171 : Fin 205).val = 171 := rfl
@[simp] theorem fin172 : (172 : Fin 205).val = 172 := rfl
@[simp] theorem fin173 : (173 : Fin 205).val = 173 := rfl
@[simp] theorem fin174 : (174 : Fin 205).val = 174 := rfl
@[simp] theorem fin175 : (175 : Fin 205).val = 175 := rfl
@[simp] theorem fin176 : (176 : Fin 205).val = 176 := rfl
@[simp] theorem fin177 : (177 : Fin 205).val = 177 := rfl
@[simp] theorem fin178 : (178 : Fin 205).val = 178 := rfl
@[simp] theorem fin179 : (179 : Fin 205).val = 179 := rfl
@[simp] theorem fin180 : (180 : Fin 205).val = 180 := rfl
@[simp] theorem fin181 : (181 : Fin 205).val = 181 := rfl
@[simp] theorem fin182 : (182 : Fin 205).val = 182 := rfl
@[simp] theorem fin183 : (183 : Fin 205).val = 183 := rfl
@[simp] theorem fin184 : (184 : Fin 205).val = 184 := rfl
@[simp] theorem fin185 : (185 : Fin 205).val = 185 := rfl
@[simp] theorem fin186 : (186 : Fin 205).val = 186 := rfl
@[simp] theorem fin187 : (187 : Fin 205).val = 187 := rfl
@[simp] theorem fin188 : (188 : Fin 205).val = 188 := rfl
@[simp] theorem fin189 : (189 : Fin 205).val = 189 := rfl
@[simp] theorem fin190 : (190 : Fin 205).val = 190 := rfl
@[simp] theorem fin191 : (191 : Fin 205).val = 191 := rfl
@[simp] theorem fin192 : (192 : Fin 205).val = 192 := rfl
@[simp] theorem fin193 : (193 : Fin 205).val = 193 := rfl
@[simp] theorem fin194 : (194 : Fin 205).val = 194 := rfl
@[simp] theorem fin195 : (195 : Fin 205).val = 195 := rfl
@[simp] theorem fin196 : (196 : Fin 205).val = 196 := rfl
@[simp] theorem fin197 : (197 : Fin 205).val = 197 := rfl
@[simp] theorem fin198 : (198 : Fin 205).val = 198 := rfl
@[simp] theorem fin199 : (199 : Fin 205).val = 199 := rfl
@[simp] theorem fin200 : (200 : Fin 205).val = 200 := rfl
@[simp] theorem fin201 : (201 : Fin 205).val = 201 := rfl
@[simp] theorem fin202 : (202 : Fin 205).val = 202 := rfl
@[simp] theorem fin203 : (203 : Fin 205).val = 203 := rfl
@[simp] theorem fin204 : (204 : Fin 205).val = 204 := rfl

theorem wordMask (v : Val) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes

macro "check_rpc_partial_step" : tactic =>
  `(tactic| simp [step, Cpu.stopped, *, Op.lockIllegal, Operand.locked,
      show imulrEncodable .q = true by decide, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset, Regs.get,
      effect,plus,zero,shiftRight,shiftLeft, VarintPut.X86_64.write_byte, callEffect, Cpu.push, load, store, Flags.shiftCount, Flags.addResult, Flags.subResult,
      BitVec.zero_sub, BitVec.and_self, Value.sar, Value.trunc, Size.mask, BitVec.and_allOnes, wordMask,
      Value.signExt, BitVec.signExtend_eq, Cpu.writeMem, Scale.toVal, Flags.inc, Flags.dec,
      ShellSize.X86_64.imul_low, ShellSize.X86_64.multiplied, BitVec.add_assoc])

end Libp2p.RpcPartial.X86_64
